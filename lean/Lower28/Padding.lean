module
public import Lower28.Model

@[expose] public section

open scoped BigOperators
namespace Lower28

def rectPair (b Y : Rect) : K := ∑ j, ∑ k, b j k * Y j k

/-- Existence of an n-term bilinear algorithm, with no symmetry or
nonvanishing conditions on its coefficients. -/
def HasAlgorithm (n : ℕ) : Prop :=
  ∃ (a : Fin n → Square) (b c : Fin n → Rect),
    ∀ (X : Square) (Y : Rect) (j : Fin 3) (k : Fin 4),
      (∑ i, squarePair (a i) X * rectPair (b i) Y * c i j k) = ∑ t, X j t * Y t k

theorem hasAlgorithm_27_iff : HasAlgorithm 27 ↔ ∃ a b c, Computes a b c := Iff.rfl

private theorem pad_one {n : ℕ} (h : HasAlgorithm n) : HasAlgorithm (n + 1) := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨Fin.cons 0 a, Fin.cons 0 b, Fin.cons 0 c, fun X Y j k => ?_⟩
  rw [Fin.sum_univ_succ]
  simpa only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_zero, zero_add] using h X Y j k

theorem pad_to {n m : ℕ} (h : HasAlgorithm n) (hn : n ≤ m) : HasAlgorithm m := by
  induction m, hn using Nat.le_induction with
  | base => exact h
  | succ m hm ih => exact pad_one ih

end Lower28
