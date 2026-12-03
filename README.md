# A lower bound of 28 for binary 3 × 3 by 3 × 4 matrix multiplication

**Wusiyuan Sun** ([Lotus-in-Igne](https://github.com/Lotus-in-Igne)) · Shanghai University · 3 December 2026

[Read the paper](output/pdf/rank334.pdf) · [LaTeX source](paper/rank334.tex) · [Lean theorem](lean/cubic/Exclude27.lean) · [Verification transcript](verification/audit.txt)

Every bilinear formula for multiplying a 3 × 3 matrix by a 3 × 4 matrix over the two-element field uses **at least 28 products**. A length-29 formula is known. The remaining question is whether a length-28 formula exists. Tomar gives the previous lower bound of 27 in Theorem 1.1, describes the upper-bound witness in Section 7 and poses the question in Section 8. [Tomar, 2026](https://hexagonmath.org/pdf/2611.00372v2)

| Matrix multiplication format | Lower bound | Where to check |
| --- | ---: | --- |
| ⟨3,3,4⟩ | 28 | Theorem 1 and `Lower28.bilinear_rank_ge_28` |
| ⟨3,4,4⟩ | 32 | Corollary 2, one substitution and cyclic symmetry |
| ⟨4,4,4⟩ | 36 | Corollary 2, a second substitution |

## The argument

A hypothetical 27-product identity gives two length-27 binary codes. At least one code has a weight-four word coming from a rank-one matrix. Removing its four positions leaves 23 distinct nonzero labels on a six-dimensional input space. Let `k` count the labels of rank two. There are at least eight.

On the 42 rank-two inputs, let `D` be the sum of the output shortening dimensions after quotienting out the same four-word. Grouping the inputs into fourteen pencils gives `4k ≤ D + 6`. Counting generators on the seven points of a Fano plane gives `D + 6 < 4k`. The contradiction excludes 27 products, and padding excludes shorter formulas.

| Step | Source |
| --- | --- |
| Statement in terms of arbitrary linear forms, coordinate formulation and padding | [Exclude27](lean/cubic/Exclude27.lean), [Basic](lean/Lower28/Basic.lean), [Padding](lean/Lower28/Padding.lean) |
| Cubic imports and two-column rigidity | [CubeBounds](lean/cubic/CubeBounds.lean), [CapCounts](lean/cubic/CapCounts.lean), [TwoColumns](lean/Lower28/TwoColumns.lean) |
| Marked hyperplane bounds | [MarkedCorner](lean/Lower28/MarkedCorner.lean), [MarkedRankTwo](lean/Lower28/MarkedRankTwo.lean), [RowPointProof](lean/Lower28/RowPointProof.lean) |
| The four-word and its exterior | [MarkedFull](lean/Lower28/MarkedFull.lean), [PlaneProof](lean/Lower28/PlaneProof.lean), [FourTen](lean/Lower28/FourTen.lean), [PencilExterior](lean/Lower28/PencilExterior.lean) |
| Opposing counts | [PencilEleven](lean/Lower28/PencilEleven.lean), [PencilLower](lean/Lower28/PencilLower.lean), [PencilGeometry](lean/Lower28/PencilGeometry.lean), [PencilFano](lean/Lower28/PencilFano.lean), [PencilUpper](lean/Lower28/PencilUpper.lean) |

## Reproducing the Lean check

Use Bash, Python 3.9 or later, Git, Lean 4.30.0 via elan, curl, shasum, Zstandard and tar. The two compressed cubic exports total approximately 1.05 GB. They expand to about 4.53 GB plus manifests. Mathlib and local build products require additional space. The verification run used an Apple silicon Mac.

From the root of a fresh checkout, prepare the pinned Mathlib dependency. Its revision is `c5ea00351c28e24afc9f0f84379aa41082b1188f`. [Dependency manifest](lean/lake-manifest.json)

```bash
cd lean
lean --version
lake exe cache get
lake --no-cache build Cli
```

The verifier loads each library in the pinned manifest. The last command builds the Cli library locally if the Mathlib cache did not supply it.

Download the two public object archives from Tomar's versioned Zenodo record. In the same directory, run the following in Bash. Each file is checked before extraction. [Zenodo record 23304899](https://doi.org/10.5281/zenodo.23304899)

```bash
(
  set -euo pipefail
  mkdir -p .lake/archives .lake/r22k
  cd .lake/archives
  for name in r22k_oleans_ours.tar.zst r22k_oleans_port_ir.tar.zst
  do
    curl -fL --retry 3 -o "$name" "https://zenodo.org/api/records/23304899/files/$name/content"
  done
  shasum -a 256 -c ../../../verification/archives.sha256
  for name in r22k_oleans_ours.tar.zst r22k_oleans_port_ir.tar.zst
  do
    zstd -dc "$name" | tar -xf - -C ../r22k
  done
)
```

Run the end-to-end check from `lean/`.

```bash
bash verify.sh
```

The [verification script](lean/verify.sh) checks two pinned manifests, the sizes and SHA-256 hashes of 6,416 public Lean objects and 406 IR files, and the absence of extra files in the export directory. It follows the imports of [Audit.lean](lean/cubic/Audit.lean) and compiles 90 local modules into a new `.lake/verify.*/lib` directory. Each run writes a separate `verify.log`. The audit prints the formal statements and checks the exact axiom set `propext`, `Classical.choice`, `Quot.sound` for the designated declarations. A successful run ends with the following lines.

```text
All axiom checks passed.
Success. Compiled 90 local Lean modules.
Checked Lower28.exclude27, Lower28.rank_ge_28 and Lower28.bilinear_rank_ge_28.
```

For a prepared machine, `LEAN_BIN` selects the directory containing the Lean executable, `LOWER28_PACKAGES` selects a built Lake packages directory, and `R22K_LIB` selects the directory containing the two extracted manifests and objects. The defaults use `lean` on the command path, `.lake/packages` and `.lake/r22k`, respectively.

### Scope and provenance

The main dependency is the public export of Tomar's formal cubic rank proof. The local proofs use `R22K.Final.rank_ge_23` and the archived class bounds `HC.rr_all`. The check loads those compiled declarations. Reconstructing the upstream private proof bodies has its own data and compute requirements. The upstream project documents these and the role of Rudich and Rousseau's proof. [Cubic theorem](https://arxiv.org/abs/2610.11823) · [Upstream verification coverage](https://github.com/tejasvi/rank333-f2-kernel/blob/0c7c6173c3dc91cf63972f1fe8980b726dd6a8e6/THEOREM.md#coverage) · [Archive inventory](https://github.com/tejasvi/rank333-f2-kernel/blob/0c7c6173c3dc91cf63972f1fe8980b726dd6a8e6/ZENODO.md)

The paper presents the two counting arguments and gives the proof structure of the longer certificate-based lemmas. The Lean conclusion concerns the binary bilinear rank of ⟨3,3,4⟩. The other two bounds follow on paper from the substitution argument in Corollary 2.

## Building the paper

From the repository root, use Tectonic. The included PDF was built with Tectonic 0.17.

```bash
mkdir -p output/pdf
tectonic -o output/pdf paper/rank334.tex
```

## Attribution and citation

The author initiated and directed the research. AI agents working through Codex developed the mathematical arguments, implemented the Lean proofs and computational checks, and drafted the paper. The manuscript, formal statements, dependency information and verification transcript are supplied together for review.

Wusiyuan Sun. *A lower bound of 28 for binary 3 × 3 by 3 × 4 matrix multiplication*. 3 December 2026. [Citation metadata](CITATION.cff)
