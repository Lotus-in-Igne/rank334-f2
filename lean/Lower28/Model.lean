module
public import Lower28.Basic

@[expose] public section

open scoped BigOperators
namespace Lower28

def squarePair (a X : Square) : K := ∑ j, ∑ k, a j k * X j k

def rectCode (b : Fin 27 → Rect) : Code where
  toFun Y i := ∑ j, ∑ k, b i j k * Y j k
  map_add' Y Z := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' t Y := by ext i; simp [Finset.mul_sum, mul_left_comm]

/-- All inputs, all twelve outputs, and arbitrary coefficients, including zeros. -/
def Computes (A : Labels) (b c : Fin 27 → Rect) : Prop :=
  ∀ (X : Square) (Y : Rect) (j : Fin 3) (k : Fin 4),
    (∑ i, squarePair (A i) X * rectCode b Y i * c i j k) = ∑ t, X j t * Y t k

theorem project_flip (A : Labels) (p x : Vec) :
    response (project (flip A) x) p = response (project A p) x := by
  ext i
  simp only [response, dotProduct, project, flip, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  funext j
  congr 1
  funext k
  ring

theorem transpose_identities {A : Labels} {B C : Code} (ht : Identities A B C) :
    Identities (flip A) C B := by
  intro x p Z Y
  rw [project_flip, dotProduct_comm]
  rw [← ht p x Y Z]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem contraction {A : Labels} {b c : Fin 27 → Rect} (h : Computes A b c) :
    Identities A (rectCode b) (rectCode c) := by
  intro p x Y Z
  let X : Square := fun j k => p j * x k
  have hs (i : Fin 27) : response (project A p) x i = squarePair (A i) X := by
    simp only [response, dotProduct, project, Finset.sum_mul, squarePair, X]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hout (j : Fin 3) (k : Fin 4) :
      (∑ i, squarePair (A i) X * rectCode b Y i * c i j k) = p j * evalRow x Y k := by
    rw [h X Y j k]
    change (∑ t, p j * x t * Y t k) = p j * ∑ t, x t * Y t k
    simp only [Finset.mul_sum, mul_assoc]
  simp_rw [hs]
  let g (i : Fin 27) := squarePair (A i) X * rectCode b Y i
  change (∑ i, g i * ∑ j, ∑ k, c i j k * Z j k) = _
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, ∑ k, (p j * evalRow x Y k) * Z j k := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      simp only [g, hout]
    _ = _ := by
      rw [Finset.sum_comm]
      change (∑ k, ∑ j, p j * evalRow x Y k * Z j k) =
        ∑ k, evalRow x Y k * ∑ j, p j * Z j k
      simp only [Finset.mul_sum, mul_left_comm, mul_assoc]

end Lower28
