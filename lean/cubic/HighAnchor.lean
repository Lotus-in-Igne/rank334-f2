module
public import Top.Base

@[expose] public section

namespace R22KBridge

open RootSound

-- In the row-major nine-bit encoding, 7 selects a row and 73 selects a column.
private def rowFlag (x : ℕ) (i : Fin 3) : ZMod 2 :=
  if ((x >>> (3 * i.val)) &&& 7) = 0 then 0 else 1

private def colFlag (x : ℕ) (j : Fin 3) : ZMod 2 :=
  if ((x >>> j.val) &&& 73) = 0 then 0 else 1

-- Check the published witnesses, falling back to an explicit outer product.
set_option maxRecDepth 8192 in
private theorem anchorCases : ∀ k : Fin 512,
    let x := k.val
    let y := C3.actN (Top.pwT x) (Top.pwP x) (Top.pwQ x) x
    (C3.isGL (Top.pwP x) = true ∧ C3.isGL (Top.pwQ x) = true ∧ (y = 10 ∨ y = 84)) ∨
      toM3 x = fun i j => rowFlag x i * colFlag x j := by
  decide +kernel

theorem highAnchor (x : ℕ) (hx : x < 512)
    (hn : ¬ ∃ u v : Fin 3 → ZMod 2, toM3 x = fun i j => u i * v j) :
    ∃ (t : Bool) (P Q : ℕ), C3.isGL P = true ∧ C3.isGL Q = true ∧
      (C3.actN t P Q x = 10 ∨ C3.actN t P Q x = 84) := by
  rcases anchorCases ⟨x, hx⟩ with h | h
  · exact ⟨Top.pwT x, Top.pwP x, Top.pwQ x, h⟩
  · exact (hn ⟨rowFlag x, colFlag x, h⟩).elim

end R22KBridge
