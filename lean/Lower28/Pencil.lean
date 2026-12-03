module
public import Lower28.FourCase

@[expose] public section
namespace Lower28.Pencil

open scoped BigOperators Matrix

/-- A rank-two test, written in the coordinates of a row chart. -/
def high (X : RowBox) : Prop := X 0 ≠ 0 ∧ X 1 ≠ 0 ∧ X 0 ≠ X 1

instance (X : RowBox) : Decidable (high X) := by unfold high; infer_instance

def tests : Finset RowBox := Finset.univ.filter high

/-- The other tests in the same pencil are turn X and turn (turn X). -/
def turn (X : RowBox) : RowBox := ![X 1, X 0 + X 1]

def live (a : RowLabels) (X : RowBox) : Slots := hits (fun i => rowPair (a i) X)

def silent (a : RowLabels) (X : RowBox) : Slots := (live a X)ᶜ

def joint (a : RowLabels) (X : RowBox) : Slots := silent a X ∩ silent a (turn X)

def countHigh (a : RowLabels) : ℕ := (Finset.univ.filter fun i => high (a i)).card

noncomputable def excess (L : Code) (a : RowLabels) (X : RowBox) : ℕ :=
  dim (onSlots L (silent a X)) - 1

/-- Bounds available in both orientations, including on the exceptional row. -/
structure Facts : Prop where
  cube : Cube23
  point : CubePoint
  planes : CubePlanes
  pair : PairBounds
  six : ∀ {A : Labels} {B C : Code}, Identities A B C → planeSix B
  nine : ∀ {A : Labels} {B C : Code}, Identities A B C → ∀ p : Vec, p ≠ 0 →
    (fibre (project A p) 0).card ≤ 9
  gap : ∀ {A : Labels} {B C : Code}, Identities A B C → ∀ u : Vec, ∀ Z ∈ pure u,
    Z ≠ 0 → wt (C Z) = 4 ∨ 8 ≤ wt (C Z)

/-- Deleting the four slots of the exceptional word leaves distance at least seven. -/
def ExteriorSeven : Prop :=
  ∀ (F : FourCase) (W : Rect), W ∈ pure F.u → W ≠ 0 → W ≠ lineMap F.u F.v →
    7 ≤ (hits (F.C W) \ F.active).card

end Lower28.Pencil
