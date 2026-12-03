module
public import Lower28.CubeCounts
public import Lower28.ThinMasks

@[expose] public section

open scoped BigOperators

namespace Lower28

def embedThin (x : Six) : Square :=
  fun i j => if h : j.val < 2 then thinOf x i ⟨j.val, h⟩ else 0

def third (r : Fin 3) : Square := Pi.single r (Pi.single 2 1)

noncomputable def extras (d : ℕ) : Finset Square :=
  (Finset.univ.image third) ∪ ((Finset.univ.filter (mark d)).image embedThin)

def countAway (d k : ℕ) : Prop :=
  ∀ (n : ℕ) (a b c : Fin n → Square), CubeEq a b c →
    k ≤ (Finset.univ.filter fun s => a s ∉ extras d).card

private def output (c : Thin) : Square :=
  fun j i => if h : j.val < 2 then c i ⟨j.val, h⟩ else 0

private lemma thin_entries {A : Labels} {b : Fin 27 → Six} {C : ThinLabels} {J : Slots}
    (ht : ThinFormula A (thinOf ∘ b) C J) (i j j' k k' i' : Fin 3) :
    (∑ s ∈ J, embedThin (b s) i j * output (C s) j' k * A s k' i') =
      if j.val < 2 ∧ j = j' ∧ k = k' ∧ i = i' then 1 else 0 := by
  by_cases hj : j.val < 2
  · by_cases hj' : j'.val < 2
    · have he := ht k' i' i k ⟨j.val, hj⟩ ⟨j'.val, hj'⟩
      simpa [embedThin, output, hj, hj', Fin.ext_iff, eq_comm, and_comm, and_left_comm,
        and_assoc, mul_comm, mul_left_comm, mul_assoc] using he
    · have hne : j ≠ j' := by rintro rfl; contradiction
      simp [output, hj', hne]
  · simp [embedThin, hj]

private lemma third_entries (i j j' k k' i' : Fin 3) :
    (∑ q : Fin 3 × Fin 3, third q.1 i j * third q.2 k j' *
      (Pi.single q.2 (Pi.single q.1 1) : Square) k' i') =
      if j = 2 ∧ j = j' ∧ k = k' ∧ i = i' then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  simp [third, Pi.single_apply, ite_apply, mul_ite, ite_and, eq_comm]
  by_cases hj : j = 2
  · subst j
    simp only [← ite_and, true_and, eq_comm, and_comm, and_left_comm, and_assoc]
  · simp [hj]

/-- After rotation, the nine new terms have first factor in the third column.
Only unmarked original slots can contribute to the outside count. -/
private lemma count_marked {A : Labels} {b : Fin 27 → Six} {C : ThinLabels} {J : Slots}
    (ht : ThinFormula A (thinOf ∘ b) C J) {d m : ℕ} (hc : countAway d m) :
    m + (J.filter fun s => mark d (b s)).card ≤ J.card := by
  classical
  let T := ↥J ⊕ (Fin 3 × Fin 3)
  let a' : T → Square := Sum.elim (fun s => embedThin (b s)) (fun q => third q.1)
  let b' : T → Square := Sum.elim (fun s => output (C s)) (fun q j k => third q.2 k j)
  let c' : T → Square := Sum.elim (fun s => A s) (fun q => Pi.single q.2 (Pi.single q.1 1))
  let e := (Fintype.equivFin T).symm
  have heq : CubeEq (a' ∘ e) (b' ∘ e) (c' ∘ e) := by
    intro i j j' k k' i'
    let term (s : T) := a' s i j * b' s j' k * c' s k' i'
    change (∑ s, term (e s)) = _
    rw [e.sum_comp term, Fintype.sum_sum_type]
    have hleft : (∑ s : J, term (Sum.inl s)) =
        if j.val < 2 ∧ j = j' ∧ k = k' ∧ i = i' then 1 else 0 := by
      rw [← thin_entries ht, ← Finset.sum_coe_sort J]
      rfl
    have hright : (∑ q : Fin 3 × Fin 3, term (Sum.inr q)) =
        if j = 2 ∧ j = j' ∧ k = k' ∧ i = i' then 1 else 0 :=
      third_entries i j j' k k' i'
    rw [hleft, hright]
    by_cases hj : j = 2
    · simp [hj]
    · have hsmall : j.val < 2 := by omega
      simp [hj, hsmall]
  have hthird (q : Fin 3 × Fin 3) : a' (Sum.inr q) ∈ extras d :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q.1, Finset.mem_univ _, rfl⟩)
  have hmarked (s : Fin 27) (hs : mark d (b s)) : embedThin (b s) ∈ extras d :=
    Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨b s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
  have hlow := hc _ _ _ _ heq
  rw [Finset.card_filter] at hlow
  change m ≤ ∑ s, if a' (e s) ∉ extras d then 1 else 0 at hlow
  rw [e.sum_comp (fun s => if a' s ∉ extras d then 1 else 0), Fintype.sum_sum_type] at hlow
  simp only [hthird, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero, add_zero] at hlow
  change m ≤ ∑ s : J, if embedThin (b s) ∉ extras d then 1 else 0 at hlow
  rw [Finset.sum_coe_sort J (fun s => if embedThin (b s) ∉ extras d then 1 else 0)] at hlow
  refine (Nat.add_le_add_right hlow _).trans ?_
  rw [Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : mark d (b s)
  · simp [hs, hmarked s hs]
  · simp only [hs, ↓reduceIte, add_zero]
    split_ifs <;> omega

theorem caps_of_counts (h1 : ∀ i, countAway (pairMask i) 14)
    (h2 : ∀ i, countAway (quadMask i) 12) : ThinCaps := by
  intro A b C J ht hn
  constructor
  · intro i
    have := count_marked ht (h1 i)
    omega
  · intro i
    have := count_marked ht (h2 i)
    omega

end Lower28
