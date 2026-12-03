#!/usr/bin/env bash
set -euo pipefail

project_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
exec python3 -u - "$project_dir" "$@" <<'PY'
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


MANIFESTS = {
    "MANIFEST_r22k_oleans_ours.tsv":
        "3d98a817eed735723a5537733006883930aa990fd3b5788c617def7e76ea6c1c",
    "MANIFEST_r22k_oleans_port_ir.tsv":
        "29c10e49d8038f125881a25de5bdca23f83f9afd9748c12e2e1acccd5553b4fb",
}
IMPORT = re.compile(r"^[ \t]*(?:(?:public|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([\w.]+)", re.M)


def object_path(module, kind="olean"):
    return Path(*module.split(".")).with_suffix("." + kind)


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def verify_archive(archive, record):
    record(f"Checking the R22K export in {archive}")
    actual = set()
    for path in archive.rglob("*"):
        if path.is_symlink():
            raise ValueError(f"Symlink in the archive {path}")
        if path.is_file():
            actual.add(path.relative_to(archive))
        elif not path.is_dir():
            raise ValueError(f"Special file in the archive {path}")

    expected = {}
    for name, digest in MANIFESTS.items():
        manifest = archive / name
        if sha256(manifest) != digest:
            raise ValueError(f"Manifest SHA-256 mismatch for {manifest}")
        record(f"Manifest SHA-256 {digest}  {name}")
        for line in manifest.read_text(encoding="utf-8").splitlines()[2:]:
            if name == "MANIFEST_r22k_oleans_ours.tsv":
                module, _, checksum, size, _ = line.split("\t")
                kind = "olean"
            else:
                module, kind, _, checksum, size = line.split("\t")
            expected[object_path(module, kind)] = (int(size), checksum)

    expected_files = expected.keys() | {Path(name) for name in MANIFESTS}
    missing = expected_files - actual
    extra = actual - expected_files
    if missing:
        raise ValueError(f"Missing file in the archive {min(missing)}")
    if extra:
        raise ValueError(f"Unexpected file in the archive {min(extra)}")
    for relative, (size, digest) in expected.items():
        path = archive / relative
        if path.stat().st_size != size or sha256(path) != digest:
            raise ValueError(f"Archive checksum or size mismatch for {path}")
    record(f"Verified {len(expected)} object and IR files")
    final = object_path("R22K.Final")
    record(f"R22K.Final SHA-256 {expected[final][1]}  {archive / final}")


def local_sources(project):
    sources = {"Lower28": project / "Lower28.lean"}
    sources.update((f"Lower28.{p.stem}", p) for p in sorted((project / "Lower28").glob("*.lean")))
    sources.update((p.stem, p) for p in sorted((project / "cubic").glob("*.lean")))
    ordered = {}
    visiting = set()

    def visit(module):
        if module in ordered:
            return
        if module in visiting:
            raise ValueError(f"Local import cycle at {module}")
        visiting.add(module)
        source = sources.get(module)
        if source is None:
            raise ValueError(f"Missing local Lean source for {module}")
        if source.resolve() != source:
            raise ValueError(f"Symlink in source path {source}")
        for dependency in IMPORT.findall(source.read_text(encoding="utf-8")):
            if dependency in sources or dependency.startswith("Lower28."):
                visit(dependency)
        visiting.remove(module)
        ordered[module] = source

    visit("Audit")
    return ordered


def package_libraries(project, packages):
    manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
    libraries = []
    for package in manifest["packages"]:
        library = packages / package["name"] / ".lake/build/lib/lean"
        if not library.is_dir():
            raise ValueError(f"Missing library {library}. Prepare the mathlib cache and dependencies first.")
        libraries.append(library.resolve())
    return libraries


def compile_sources(project, output, lean, environment, sources, record):
    for module, source in sources.items():
        root = source.parent if source.parent == project / "cubic" else project
        obj = output / object_path(module)
        obj.parent.mkdir(parents=True, exist_ok=True)
        record(f"Compiling {source.relative_to(project)} → {obj.relative_to(output.parent)}")
        command = [str(lean), "-j", "1", "-R", str(root), "-o", str(obj), str(source)]
        with subprocess.Popen(command, cwd=project, env=environment,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf-8", errors="replace") as process:
            for line in process.stdout:
                record(line.rstrip("\n"))
            status = process.wait()
        if status:
            raise ValueError(f"Lean exited with status {status} for {source}")
        if not obj.is_file() or obj.is_symlink():
            raise ValueError(f"Missing fresh Lean object {obj}")


def main():
    parser = argparse.ArgumentParser(
        prog="verify.sh", description="Build and check Lower28 from source.",
        epilog="Override dependencies with LEAN_BIN, R22K_LIB and LOWER28_PACKAGES.",
    )
    parser.parse_args(sys.argv[2:])
    project = Path(sys.argv[1])
    lake = project / ".lake"
    if lake.is_symlink():
        raise ValueError(f"Use a real output directory at {lake}")
    lake.mkdir(exist_ok=True)
    run_dir = Path(tempfile.mkdtemp(prefix="verify.", dir=lake))
    output = run_dir / "lib"
    output.mkdir()
    log_path = run_dir / "verify.log"
    with log_path.open("x", encoding="utf-8", buffering=1) as log:
        def record(message):
            print(message, file=log)
            print(message)

        record(f"Log {log_path}")
        record(f"Output directory {output}")
        try:
            if "LEAN_BIN" in os.environ:
                lean = Path(os.environ["LEAN_BIN"]).expanduser().resolve() / "lean"
            else:
                lean = "lean"
            archive = Path(os.environ.get("R22K_LIB", lake / "r22k")).expanduser().resolve()
            packages = Path(os.environ.get(
                "LOWER28_PACKAGES", lake / "packages"
            )).expanduser().resolve()
            libraries = [output, archive, *package_libraries(project, packages)]
            if any(os.pathsep in str(path) for path in libraries):
                raise ValueError("Directory name contains a search path separator.")
            environment = os.environ.copy()
            environment["LEAN_PATH"] = os.pathsep.join(map(str, libraries))
            environment.pop("LEAN_SRC_PATH", None)
            environment.pop("LEAN_SYSROOT", None)
            record(f"Lean executable {lean}")
            version = subprocess.check_output([str(lean), "--version"], env=environment, text=True)
            record(version.strip())
            if not version.startswith("Lean (version 4.30.0,"):
                raise ValueError("Set LEAN_BIN to the bin directory for Lean 4.30.0.")

            sources = local_sources(project)
            for library in libraries[1:]:
                for module in sources:
                    if (library / object_path(module)).exists():
                        raise ValueError(f"Local module {module} found in external library {library}")
            record(f"LEAN_PATH={environment['LEAN_PATH']}")
            verify_archive(archive, record)
            compile_sources(project, output, lean, environment, sources, record)
            record(f"Success. Compiled {len(sources)} local Lean modules.")
            record("Checked Lower28.exclude27, Lower28.rank_ge_28 and Lower28.bilinear_rank_ge_28.")
        except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
            record(f"Verification failed. {error}")
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
PY
