module
public import Lower28.Pencil

@[expose] public section
namespace Lower28.Pencil

open scoped BigOperators

private theorem add_turn (X : RowBox) : X + turn X = turn (turn X) := by
  funext r
  fin_cases r <;> rfl

private theorem turn_three (X : RowBox) : turn (turn (turn X)) = X := by
  rw [← add_turn (turn X), ← add_turn X, add_left_comm, ZModModule.add_self, add_zero]

private theorem pair_turn_add (a X : RowBox) :
    rowPair a (turn (turn X)) = rowPair a X + rowPair a (turn X) := by
  rw [← add_turn, map_add]

private theorem mem_silent (a : RowLabels) (X : RowBox) (i : Fin 27) :
    i ∈ silent a X ↔ rowPair (a i) X = 0 := by
  simp [silent, live, hits]

private theorem silent_union_inter (a : RowLabels) (X : RowBox) :
    (silent a X ∪ silent a (turn X)) ∩ silent a (turn (turn X)) = joint a X := by
  ext i
  simp only [joint, Finset.mem_inter, Finset.mem_union, mem_silent, pair_turn_add]
  constructor
  · rintro ⟨h | h, hsum⟩
    · exact ⟨h, by simpa [h] using hsum⟩
    · exact ⟨by simpa [h] using hsum, h⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨Or.inl h₁, by simp [h₁, h₂]⟩

private theorem onSlots_mono (L : Code) {I J : Slots} (h : I ⊆ J) :
    onSlots L I ≤ onSlots L J :=
  fun _ hY i hi => hY i (fun hI => hi (h hI))

private theorem onSlots_inf (L : Code) (I J : Slots) :
    onSlots L I ⊓ onSlots L J = onSlots L (I ∩ J) := by
  refine le_antisymm ?_ (le_inf (onSlots_mono L Finset.inter_subset_left)
    (onSlots_mono L Finset.inter_subset_right))
  rintro Y ⟨hI, hJ⟩ i hi
  rw [Finset.mem_inter, not_and_or] at hi
  exact hi.elim (hI i) (hJ i)

theorem cyclic_dim (L : Code) (a : RowLabels) (X : RowBox) (U : Submodule K Rect)
    (h1 : onSlots L (silent a X) ≤ U) (h2 : onSlots L (silent a (turn X)) ≤ U)
    (h3 : onSlots L (silent a (turn (turn X))) ≤ U) :
    dim (onSlots L (silent a X)) + dim (onSlots L (silent a (turn X))) +
      dim (onSlots L (silent a (turn (turn X)))) ≤ dim U + 2 * dim (onSlots L (joint a X)) := by
  let A := onSlots L (silent a X)
  let B := onSlots L (silent a (turn X))
  let C := onSlots L (silent a (turn (turn X)))
  let J := onSlots L (joint a X)
  have hAB : A ⊓ B = J := onSlots_inf L _ _
  have hABC : (A ⊔ B) ⊓ C = J := by
    have hsup : A ⊔ B ≤ onSlots L (silent a X ∪ silent a (turn X)) :=
      sup_le (onSlots_mono L Finset.subset_union_left) (onSlots_mono L Finset.subset_union_right)
    have hinter : onSlots L (silent a X ∪ silent a (turn X)) ⊓ C = J := by
      dsimp only [C, J]
      rw [onSlots_inf, silent_union_inter]
    apply le_antisymm
    · rw [← hinter]
      exact inf_le_inf_right C hsup
    · apply le_inf
      · rw [← hAB]
        exact inf_le_left.trans le_sup_left
      · rw [← hinter]
        exact inf_le_right
  have dAB : dim (A ⊔ B) + dim J = dim A + dim B := by
    rw [← hAB]
    exact Submodule.finrank_sup_add_finrank_inf_eq A B
  have dABC : dim (A ⊔ B ⊔ C) + dim J = dim (A ⊔ B) + dim C := by
    rw [← hABC]
    exact Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ B) C
  have dU : dim (A ⊔ B ⊔ C) ≤ dim U := Submodule.finrank_mono (sup_le (sup_le h1 h2) h3)
  change dim A + dim B + dim C ≤ dim U + 2 * dim J
  omega

theorem cyclic_card (a : RowLabels) (X : RowBox) :
    (live a X).card + (live a (turn X)).card + (live a (turn (turn X))).card +
      2 * (joint a X).card = 54 := by
  have count : ∀ p q : K,
      (if p ≠ 0 then 1 else 0 : ℕ) + (if q ≠ 0 then 1 else 0) +
        (if p + q ≠ 0 then 1 else 0) + 2 * (if p = 0 ∧ q = 0 then 1 else 0) = 2 := by
    decide +kernel
  rw [Finset.card_eq_sum_ite (Finset.subset_univ (live a X)),
    Finset.card_eq_sum_ite (Finset.subset_univ (live a (turn X))),
    Finset.card_eq_sum_ite (Finset.subset_univ (live a (turn (turn X)))),
    Finset.card_eq_sum_ite (Finset.subset_univ (joint a X)), Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin 27, 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [live, hits, Finset.mem_filter, Finset.mem_univ, true_and, joint,
        Finset.mem_inter, mem_silent, pair_turn_add]
      exact count (rowPair (a i) X) (rowPair (a i) (turn X))
    _ = 54 := by simp

theorem high_turn {X : RowBox} (h : high X) : high (turn X) := by
  obtain ⟨h₀, h₁, hne⟩ := h
  change X 1 ≠ 0 ∧ X 0 + X 1 ≠ 0 ∧ X 1 ≠ X 0 + X 1
  exact ⟨h₁, by rwa [← ZModModule.sub_eq_add, sub_ne_zero], fun h => h₀ (add_eq_right.mp h.symm)⟩

private theorem turn_mem_tests {X : RowBox} (h : X ∈ tests) : turn X ∈ tests := by
  simp only [tests, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  exact high_turn h

theorem cyclic_sum (f : RowBox → ℕ) :
    (∑ X ∈ tests, (f X + f (turn X) + f (turn (turn X)))) = 3 * ∑ X ∈ tests, f X := by
  have hsum (g : RowBox → ℕ) : (∑ X ∈ tests, g (turn X)) = ∑ X ∈ tests, g X :=
    Finset.sum_nbij' turn (fun X => turn (turn X))
      (fun _ hX => turn_mem_tests hX) (fun _ hX => turn_mem_tests (turn_mem_tests hX))
      (fun X _ => turn_three X) (fun X _ => turn_three X) (fun _ _ => rfl)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum (fun X => f (turn X)), hsum f]
  omega

end Lower28.Pencil
