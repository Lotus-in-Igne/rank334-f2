module
public import Lower28.Pencil

@[expose] public section
namespace Lower28.Pencil

open scoped BigOperators Matrix

private theorem rowPair_detects_zero (a : RowBox)
    (h : ∀ X : RowBox, rowPair a X = 0) : a = 0 := by
  funext r t
  have hrt := h (Matrix.single r t 1)
  change (∑ i, ∑ j, a i j * Matrix.single r t (1 : K) i j) = 0 at hrt
  simpa [Matrix.single_apply, mul_ite, ite_and] using hrt

theorem projected_labels (H : Facts) (F : FourCase) (e : RowChart F.u) :
    (∀ i, i ∈ F.active ↔ e.labels F.A i = 0) ∧
      Set.InjOn (e.labels F.A) (↑F.exterior : Set (Fin 27)) := by
  have pair (i : Fin 27) (X : RowBox) :
      squarePair (F.A i) (e.input X) = rowPair (e.labels F.A i) X := e.pair_input _ _
  have input_mem (X : RowBox) : e.input X ∈ rowCut F.u := by
    rw [← e.range_input]
    exact ⟨X, rfl⟩
  constructor
  · intro i
    rw [F.active_iff H.point i]
    constructor
    · intro hi
      exact rowPair_detects_zero _ fun X => (pair i X).symm.trans (hi _ (input_mem X))
    · intro hi X hX
      rw [← e.range_input] at hX
      obtain ⟨Y, rfl⟩ := hX
      rw [pair, hi]
      simp [rowPair]
  · intro i hi j hj hij
    refine (F.labels H.point).2 hi hj ?_
    funext X
    have hX : X.val ∈ LinearMap.range e.input := by
      simpa only [e.range_input] using X.property
    obtain ⟨Y, hy⟩ := hX
    change squarePair (F.A i) X.val = squarePair (F.A j) X.val
    rw [← hy, pair i, pair j, hij]

theorem high_count (H : Facts) (F : FourCase) (e : RowChart F.u) :
    8 ≤ countHigh (e.labels F.A) := by
  let a := e.labels F.A
  let S (p : Vec) := fibre (project F.A p) 0
  let D (p : Vec) := S p \ F.active
  let U := Finset.univ.filter fun i => high (a i)
  have row (i : Fin 27) (r : Fin 2) : a i r = project F.A (e.w r) i := rfl
  have row_add (i : Fin 27) : a i 0 + a i 1 = project F.A (e.w 0 + e.w 1) i := by
    rw [row, row]
    funext t
    simp [project, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have memS (p : Vec) (i : Fin 27) : i ∈ S p ↔ project F.A p i = 0 := by
    simp [S, fibre]
  have hsub (i : Fin 27) (hi : i ∈ F.active) :
      i ∈ S (e.w 0) ∧ i ∈ S (e.w 1) ∧ i ∈ S (e.w 0 + e.w 1) := by
    have hz : a i = 0 := ((projected_labels H F e).1 i).mp hi
    simp [memS, ← row, ← row_add, hz]
  have hsize (p : Vec) (hp : p ≠ 0) (h : F.active ⊆ S p) : (D p).card ≤ 5 := by
    have hsum := Finset.card_sdiff_add_card_eq_card h
    have h9 : (S p).card ≤ 9 := H.nine F.ht p hp
    change (D p).card + F.active.card = (S p).card at hsum
    rw [F.card_active] at hsum
    omega
  have hne (r : Fin 2) : e.w r ≠ 0 := by
    intro hr
    simpa [hr] using e.dual r r
  have hne_add : e.w 0 + e.w 1 ≠ 0 := by
    intro h
    have hd := congrArg (fun w : Vec => dotProduct w (e.y 0)) h
    simp [add_dotProduct, e.dual] at hd
  have hcover : Uᶜ ⊆ F.active ∪ D (e.w 0) ∪ D (e.w 1) ∪ D (e.w 0 + e.w 1) := by
    intro i hi
    have hlow : ¬ high (a i) := by simpa [U] using hi
    by_cases ha : i ∈ F.active
    · simp [ha]
    simp only [high, not_and_or, not_not] at hlow
    simp only [Finset.mem_union, D, Finset.mem_sdiff, memS, ← row, ← row_add,
      ha, not_false_eq_true, and_true, false_or]
    rcases hlow with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · right
      rw [h]
      funext t
      exact CharTwo.add_self_eq_zero _
  have h₀ := hsize _ (hne 0) (fun i hi => (hsub i hi).1)
  have h₁ := hsize _ (hne 1) (fun i hi => (hsub i hi).2.1)
  have h₂ := hsize _ hne_add (fun i hi => (hsub i hi).2.2)
  have hc := Finset.card_le_card hcover
  have hc₀ := Finset.card_union_le F.active (D (e.w 0))
  have hc₁ := Finset.card_union_le (F.active ∪ D (e.w 0)) (D (e.w 1))
  have hc₂ := Finset.card_union_le (F.active ∪ D (e.w 0) ∪ D (e.w 1)) (D (e.w 0 + e.w 1))
  rw [Finset.card_compl, Fintype.card_fin] at hc
  rw [F.card_active] at hc₀
  change 8 ≤ U.card
  omega

private def jointTests (a : RowBox) : Finset RowBox :=
  tests.filter fun X => rowPair a X = 0 ∧ rowPair a (turn X) = 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
/-- Count the high tests with both pairings zero by enumerating the 64 row boxes. -/
private theorem jointTests_card : ∀ a : RowBox,
    (jointTests a).card = if a = 0 then 42 else if high a then 12 else 6 := by
  decide +kernel

theorem joint_count (H : Facts) (F : FourCase) (e : RowChart F.u) :
    (∑ X ∈ tests, (joint (e.labels F.A) X).card) = 306 + 6 * countHigh (e.labels F.A) := by
  let a := e.labels F.A
  have hactive : ∀ i, i ∈ F.active ↔ a i = 0 := (projected_labels H F e).1
  have hslot (i : Fin 27) : (jointTests (a i)).card =
      (if i ∈ F.active then 42 else 0) + (if i ∈ F.exterior then 6 else 0) +
        (if high (a i) then 6 else 0) := by
    rw [jointTests_card]
    by_cases hi : i ∈ F.active
    · simp [FourCase.exterior, hi, high, (hactive i).mp hi]
    · have hz : a i ≠ 0 := fun h => hi ((hactive i).mpr h)
      by_cases hh : high (a i) <;> simp [FourCase.exterior, hi, hz, hh]
  change (∑ X ∈ tests, (joint a X).card) = 306 + 6 * countHigh a
  calc
    _ = ∑ X ∈ tests, ∑ i : Fin 27, if i ∈ joint a X then 1 else 0 := by
      exact Finset.sum_congr rfl fun X _ => Finset.card_eq_sum_ite (Finset.subset_univ _)
    _ = ∑ i : Fin 27, ∑ X ∈ tests, if i ∈ joint a X then 1 else 0 := Finset.sum_comm
    _ = ∑ i : Fin 27, (jointTests (a i)).card := by
      apply Finset.sum_congr rfl
      intro i _
      simp [jointTests, joint, silent, live, hits]
    _ = F.active.card * 42 + F.exterior.card * 6 + countHigh a * 6 := by
      simp_rw [hslot, Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [countHigh]
    _ = _ := by rw [F.card_active, F.card_exterior, Nat.mul_comm (countHigh a) 6]

end Lower28.Pencil
