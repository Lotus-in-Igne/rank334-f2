module
public import Lower28.PairLower

@[expose] public section
open scoped BigOperators
namespace Lower28

abbrev Thin := TwoRect
abbrev Bit2 := Fin 2 → K
abbrev ThinLabels := Fin 27 → Thin

def ThinFormula (A : Labels) (B C : ThinLabels) (J : Slots) : Prop :=
  ∀ (j k l m : Fin 3) (r s : Fin 2),
    (∑ i ∈ J, A i j k * B i l r * C i m s) =
      if j = m ∧ k = l ∧ r = s then 1 else 0

def bt (b : Thin) : Vec →ₗ[K] Bit2 := (Matrix.of b).vecMulLinear

def high (b : Thin) : Prop := ∀ z : Bit2, ∃ v : Vec, bt b v = z

instance (b : Thin) : Decidable (high b) := inferInstanceAs (Decidable (∀ z : Bit2, ∃ v : Vec, bt b v = z))

def heavy (B : ThinLabels) (J : Slots) : Slots := J.filter fun i => high (B i)

def thinMul (b : Thin) (v : Bit2) : Vec := (Matrix.of b).mulVec v

def pool (L b : Thin) : Prop :=
  (∀ v : Bit2, bt L (thinMul b v) = v) ∨
  ∃ (d : Vec) (h : Bit2), b = (fun i j => d i * h j) ∧ dotProduct h (bt L d) = 1

def PoolCover (B : ThinLabels) (J : Slots) (L b : Thin) : Prop :=
  high L ∧ pool L b ∧ (∀ i ∈ J, B i ≠ b ∧ pool L (B i)) ∧
  (∀ d, pool L d → d ≠ b → ∃ i ∈ J, B i = d) ∧
  (∀ i ∈ J, ∀ k ∈ J, B i = B k → i = k) ∧
  (if high b then (heavy B J).card = 3 else (heavy B J).card = 4)

def ThinCovers : Prop :=
  ∀ (A : Labels) (B C : ThinLabels) (J : Slots), ThinFormula A B C J → J.card = 15 →
    ∃ L b, PoolCover B J L b

def DyadSum (A : Labels) (B : ThinLabels) (Q : Slots) (a : Square) (b : Thin) : Prop :=
  ∀ j k l r, a j k * b l r = ∑ i ∈ Q, A i j k * B i l r

def ThinRigid : Prop :=
  ∀ (A : Labels) (B C : ThinLabels) (J : Slots), ThinFormula A B C J → J.card = 15 →
    ∀ (Q : Slots), Q ⊆ J → ∀ a b, a ≠ 0 → b ≠ 0 → DyadSum A B Q a b →
      ∃ i ∈ J, a = A i ∧ b = B i

end Lower28
