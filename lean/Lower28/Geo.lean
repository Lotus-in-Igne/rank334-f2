module
public import Lower28.CubeFull

@[expose] public section

namespace Lower28

abbrev SC := Square →ₗ[K] Word

def colBlock (w : Vec) : Submodule K Square where
  carrier := {Y | ∀ t, dotProduct (Y t) w = 0}
  zero_mem' := by simp
  add_mem' := by intro X Y hx hy t; simp [hx t, hy t]
  smul_mem' := by intro a X h t; simp [h t]

def productBC (t : Vec) (B C : SC) (i : Fin 27) : rowCut t → Square → K :=
  fun Y Z => B Y i * C Z i

/-- Cube restricted on the right by at most one equation. -/
def CubePoint : Prop :=
  ∀ (A : Labels) (B C : SC) (J : Slots) (W : Submodule K Square),
    8 ≤ Module.finrank K W → CubeMinor A B C J W → 21 ≤ J.card

/-- In codimension at most two, an 18-term restriction must contain
a whole two-column or two-row block. -/
def CubePlanes : Prop :=
  ∀ (A : Labels) (B C : SC) (J : Slots) (W : Submodule K Square),
    7 ≤ Module.finrank K W → CubeMinor A B C J W → J.card ≤ 18 →
    (∃ w ≠ 0, colBlock w ≤ W) ∨ (∃ t ≠ 0, rowCut t ≤ W)

end Lower28
