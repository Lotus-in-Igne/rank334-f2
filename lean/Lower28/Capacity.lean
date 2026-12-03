module
public import Lower28.Basic
public import Lower28.Weak

@[expose] public section

open scoped BigOperators
namespace Lower28

private def bit (x : K) : ℕ := if x ≠ 0 then 1 else 0

private lemma hits_subset {L : Code} {I : Slots} {Y : Rect}
    (hy : Y ∈ onSlots L I) : hits (L Y) ⊆ I := by
  intro i hi
  by_contra hn
  exact (Finset.mem_filter.mp hi).2 (hy i hn)

-- Translation by a word hitting i pairs the zeros and ones in column i.
private lemma column_sum (L : Code) (U : Submodule K Rect) [Fintype U]
    (i : Fin 27) (Y : U) (hy : L (Y : Rect) i ≠ 0) :
    2 * (∑ X : U, bit (L (X : Rect) i)) = Fintype.card U := by
  have toggle : ∀ a b : K, a ≠ 0 → bit b + bit (a + b) = 1 := by decide
  let f : U → ℕ := fun X => bit (L (X : Rect) i)
  have perm : (∑ X : U, f (Y + X)) = ∑ X : U, f X :=
    Equiv.sum_comp (Equiv.addLeft Y) f
  have pair (X : U) : f X + f (Y + X) = 1 := by
    change bit (L (X : Rect) i) + bit (L ((Y : Rect) + (X : Rect)) i) = 1
    rw [map_add, Pi.add_apply]
    exact toggle _ _ hy
  calc
    2 * (∑ X : U, f X) = (∑ X : U, f X) + (∑ X : U, f (Y + X)) := by
      rw [perm, two_mul]
    _ = ∑ X : U, (f X + f (Y + X)) := Finset.sum_add_distrib.symm
    _ = Fintype.card U := by simp [pair]

/-- Twice the total weight is the number of active slots times the size of the subcode. -/
lemma weight_total (L : Code) (U : Submodule K Rect) [Fintype U]
    (I : Slots) (hs : U ≤ onSlots L I) :
    ∃ a ≤ I.card, 2 * (∑ Y : U, wt (L (Y : Rect))) = a * Fintype.card U := by
  classical
  let A := Finset.univ.filter (fun i : Fin 27 => ∃ Y : U, L (Y : Rect) i ≠ 0)
  have active (i : Fin 27) : i ∈ A ↔ ∃ Y : U, L (Y : Rect) i ≠ 0 := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsub : A ⊆ I := by
    intro i hi
    obtain ⟨Y, hy⟩ := (active i).mp hi
    exact hits_subset (hs Y.property) (by simpa [hits] using hy)
  have row (Y : U) : wt (L (Y : Rect)) = ∑ i ∈ A, bit (L (Y : Rect) i) := by
    have he : hits (L (Y : Rect)) = A.filter (fun i => L (Y : Rect) i ≠ 0) := by
      ext i
      simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and, active]
      exact ⟨fun hi => ⟨⟨Y, hi⟩, hi⟩, And.right⟩
    simp only [wt, he, Finset.card_filter, bit]
  refine ⟨A.card, Finset.card_le_card hsub, ?_⟩
  simp_rw [row]
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    _ = ∑ _ ∈ A, Fintype.card U := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨Y, hy⟩ := (active i).mp hi
      exact column_sum L U i Y hy
    _ = A.card * Fintype.card U := by simp

namespace CapacityProof

lemma card_subcode (U : Submodule K Rect) [Fintype U] : Fintype.card U = 2 ^ dim U := by
  rw [dim, Module.card_fintype (Module.finBasis K U), Fintype.card_fin, ZMod.card]

-- Keep the active length a to characterize equality even when I has unused slots.
lemma plotkin (L : Code) (U : Submodule K Rect) (I : Slots)
    (h : distanceOn L U) (hs : U ≤ onSlots L I) :
    ∃ a ≤ I.card, 16 * (2 ^ dim U - 1) ≤ a * 2 ^ dim U ∧
      (16 * (2 ^ dim U - 1) = a * 2 ^ dim U ↔
        ∀ Y : Rect, Y ∈ U → Y ≠ 0 → wt (L Y) = 8) := by
  classical
  letI : Fintype U := Fintype.ofFinite U
  have hcard := card_subcode U
  let S := (Finset.univ : Finset U).erase 0
  have nz (X : U) : X ∈ S ↔ (X : Rect) ≠ 0 := by simp [S]
  have hmin : ∀ X ∈ S, 8 ≤ wt (L (X : Rect)) :=
    fun X hx => h _ X.property ((nz X).mp hx)
  have hconst : (∑ _ ∈ S, 8) = 8 * (2 ^ dim U - 1) := by
    simp [S, hcard, mul_comm]
  have hsum : (∑ X ∈ S, wt (L (X : Rect))) = ∑ X : U, wt (L (X : Rect)) :=
    Finset.sum_erase _ (by simp [wt, hits])
  obtain ⟨a, ha, ht⟩ := weight_total L U I hs
  rw [← hsum, hcard] at ht
  have hl := Finset.sum_le_sum hmin
  have he := Finset.sum_eq_sum_iff_of_le hmin
  rw [hconst] at hl he
  refine ⟨a, ha, by omega, ?_⟩
  constructor
  · intro heq Y hy hn
    let X : U := ⟨Y, hy⟩
    exact (he.mp (by omega) X ((nz X).mpr hn)).symm
  · intro hall
    have heq := he.mpr (fun X hx => (hall X X.property ((nz X).mp hx)).symm)
    omega

lemma two_pow_mono {m n : ℕ} (h : m ≤ n) : 2 ^ m ≤ 2 ^ n :=
  Nat.pow_le_pow_right (by decide) h

end CapacityProof

open CapacityProof

/-- Every nonzero word in a subcode of dimension at least four on at most
15 slots attains the minimum weight of eight. -/
lemma allEight_on (L : Code) (U : Submodule K Rect) (I : Slots) (h : distanceOn L U)
    (hs : U ≤ onSlots L I) (hi : I.card ≤ 15) (hd : 4 ≤ dim U)
    (Y : Rect) (hy : Y ∈ U) (hn : Y ≠ 0) : wt (L Y) = 8 := by
  obtain ⟨a, ha, hl, he⟩ := plotkin L U I h hs
  have hc : 16 ≤ 2 ^ dim U := two_pow_mono hd
  have hu := Nat.mul_le_mul_right (2 ^ dim U) (ha.trans hi)
  exact he.mp (by omega) Y hy hn

lemma allEight (L : Code) (U : Submodule K Rect) (I : Slots) (h : distance8 L)
    (hs : U ≤ onSlots L I) (hi : I.card ≤ 15) (hd : 4 ≤ dim U)
    (Y : Rect) (hy : Y ∈ U) (hn : Y ≠ 0) : wt (L Y) = 8 :=
  allEight_on L U I (fun Z _ => h Z) hs hi hd Y hy hn

namespace CapacityProof

private lemma short_capacity (L : Code) (U : Submodule K Rect) (I : Slots)
    (h : distanceOn L U) (hs : U ≤ onSlots L I) (hi : I.card ≤ 15) : dim U ≤ cap I.card := by
  obtain ⟨a, ha, hl, _⟩ := plotkin L U I h hs
  have hu := Nat.mul_le_mul_right (2 ^ dim U) ha
  have bound : (16 - I.card) * 2 ^ dim U ≤ 16 := by
    rw [Nat.sub_mul]
    omega
  have gap : 16 < (16 - I.card) * 2 ^ (cap I.card + 1) := by
    interval_cases I.card <;> decide
  by_contra! hd
  exact (not_lt_of_ge bound) (gap.trans_le
    (Nat.mul_le_mul_left _ (two_pow_mono (Nat.succ_le_of_lt hd))))

lemma mem_shortened {L : Code} {I : Slots} {Y : Rect} {i : Fin 27}
    (hy : Y ∈ onSlots L I) (hz : L Y i = 0) : Y ∈ onSlots L (I.erase i) := by
  intro j hj
  by_cases he : j = i
  · simpa [he] using hz
  · exact hy j (fun hm => hj (Finset.mem_erase.mpr ⟨he, hm⟩))

-- Imposing a zero at one coordinate costs at most one dimension.
lemma shorten {L : Code} {U : Submodule K Rect} {I : Slots} (hs : U ≤ onSlots L I)
    (i : Fin 27) : dim U ≤ dim (onSlots L (I.erase i) ⊓ U) + 1 := by
  let f : U →ₗ[K] K := (LinearMap.proj i).comp (L.comp U.subtype)
  have hm : (LinearMap.ker f).map U.subtype ≤ onSlots L (I.erase i) ⊓ U := by
    rintro _ ⟨Y, hy, rfl⟩
    exact ⟨mem_shortened (hs Y.property) hy, Y.property⟩
  have hk := Submodule.finrank_mono hm
  rw [Submodule.finrank_map_subtype_eq] at hk
  have hr := (LinearMap.range f).finrank_le
  rw [Module.finrank_self] at hr
  have hd := f.finrank_range_add_finrank_ker
  unfold dim
  omega

-- At length 16 the average forces a heavier word. Any zero in that word
-- would put it in a length-15 shortening where all nonzero weights are eight.
private lemma exists_full (L : Code) (U : Submodule K Rect) (I : Slots)
    (h : distanceOn L U) (hs : U ≤ onSlots L I) (hi : I.card = 16) (hd : 5 ≤ dim U) :
    ∃ Y ∈ U, hits (L Y) = I := by
  obtain ⟨a, ha, hl, he⟩ := plotkin L U I h hs
  have hc : 32 ≤ 2 ^ dim U := two_pow_mono hd
  have ha16 : a = 16 := by
    by_contra hne
    have hu := Nat.mul_le_mul_right (2 ^ dim U) (show a ≤ 15 by omega)
    omega
  have heavy : ¬ ∀ Y : Rect, Y ∈ U → Y ≠ 0 → wt (L Y) = 8 := by
    intro hall
    have heq := he.mpr hall
    rw [ha16] at heq
    omega
  push Not at heavy
  obtain ⟨Y, hy, hn, hw⟩ := heavy
  refine ⟨Y, hy, Finset.Subset.antisymm (hits_subset (hs hy)) ?_⟩
  intro i hm
  by_contra hmiss
  have hz : L Y i = 0 := by simpa [hits] using hmiss
  have hlen := Finset.card_erase_add_one hm
  have hdim := shorten hs i
  exact hw (allEight_on L (onSlots L (I.erase i) ⊓ U) (I.erase i)
    (fun Z hZ => h Z hZ.2) inf_le_left (by omega) (by omega) Y
    ⟨mem_shortened (hs hy) hz, hy⟩ hn)

-- In dimension at least six, shortening at two different slots gives full words
-- on the respective complements. Their difference has weight at most two.
lemma seventeen (L : Code) (U : Submodule K Rect) (I T : Slots)
    (hs : U ≤ onSlots L I) (hi : I.card = 17) (ht : T ⊆ I) (hc : 1 < T.card)
    (h : ∀ Y ∈ U, Y ≠ 0 → 3 ≤ wt (L Y))
    (hshort : ∀ i ∈ T, distanceOn L (onSlots L (I.erase i) ⊓ U)) : dim U ≤ 5 := by
  by_contra! hd
  have full (i : Fin 27) (hm : i ∈ T) : ∃ Y ∈ U, hits (L Y) = I.erase i := by
    have hlen := Finset.card_erase_add_one (ht hm)
    have hdim := shorten hs i
    obtain ⟨Y, hY, he⟩ := exists_full L (onSlots L (I.erase i) ⊓ U) (I.erase i)
      (hshort i hm) inf_le_left (by omega) (by omega)
    exact ⟨Y, hY.2, he⟩
  obtain ⟨i, hi', j, hj, hij⟩ := Finset.one_lt_card.mp hc
  obtain ⟨Y, hY, hy⟩ := full i hi'
  obtain ⟨Z, hZ, hz⟩ := full j hj
  have hne : Y ≠ Z := by
    intro he
    subst Z
    exact hij ((Finset.erase_inj I (ht hi')).mp (hy.symm.trans hz))
  have binary : ∀ a b : K, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
  have hsub : hits (L (Y - Z)) ⊆ {i, j} := by
    intro k hk
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have he : k ∈ hits (L Y) ↔ k ∈ hits (L Z) := by
      rw [hy, hz]
      simp [hn.1, hn.2]
    have heq : L Y k = L Z k := binary _ _ (by simpa [hits] using he)
    simp [hits, heq] at hk
  have hu : wt (L (Y - Z)) ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
  have hl := h (Y - Z) (U.sub_mem hY hZ) (sub_ne_zero.mpr hne)
  omega

private lemma cap_step (n : ℕ) (hn : 15 ≤ n) (hne : n ≠ 16) :
    cap n + 1 ≤ cap (n + 1) := by
  rcases (show n = 15 ∨ n = 17 ∨ 18 ≤ n by omega) with rfl | rfl | h
  · decide
  · decide
  · simp (disch := omega) only [cap, if_neg]
    omega

-- Past length 15 the bound increases by one at each step except at length 17.
lemma extend_bound (L : Code) (U : Submodule K Rect) (b : ℕ → ℕ)
    (hbig : ∀ n, 15 ≤ n → b n = cap n)
    (hbase : ∀ (V : Submodule K Rect) (I : Slots), V ≤ U → V ≤ onSlots L I →
      I.card ≤ 15 ∨ I.card = 17 → dim V ≤ b I.card)
    (I : Slots) (V : Submodule K Rect) (hV : V ≤ U) (hs : V ≤ onSlots L I) :
    dim V ≤ b I.card := by
  induction I using Finset.induction_on generalizing V with
  | empty => exact hbase V ∅ hV hs (by simp)
  | @insert i I hi ih =>
    by_cases hsmall : (insert i I).card ≤ 15 ∨ (insert i I).card = 17
    · exact hbase V (insert i I) hV hs hsmall
    have hlen := Finset.card_insert_of_notMem hi
    have hdim := shorten hs i
    rw [Finset.erase_insert hi] at hdim
    have hprev := ih (onSlots L I ⊓ V) (inf_le_right.trans hV) inf_le_left
    rw [hbig I.card (by omega)] at hprev
    rw [hlen, hbig (I.card + 1) (by omega)]
    exact hdim.trans ((Nat.add_le_add_right hprev 1).trans
      (cap_step I.card (by omega) (by omega)))

end CapacityProof

/-- A local distance bound suffices for the dimension bound on the given slots. -/
lemma capacity_on (L : Code) (U : Submodule K Rect) (I : Slots)
    (h : distanceOn L U) (hs : U ≤ onSlots L I) : dim U ≤ cap I.card := by
  refine extend_bound L U cap (fun _ _ => rfl) ?_ I U le_rfl hs
  intro V J hV hJ hlen
  have hv : distanceOn L V := fun Y hy => h Y (hV hy)
  rcases hlen with hsmall | h17
  · exact short_capacity L V J hv hJ hsmall
  · rw [h17]
    exact seventeen L V J J hJ h17 (by rfl) (by omega)
      (fun Y hy hn => le_trans (by decide) (hv Y hy hn)) (fun _ _ Y hy => hv Y hy.2)

/-- Dimension bound for the subcode supported on the given slots. -/
lemma capacity (L : Code) (I : Slots) (h : distance8 L) :
    dim (onSlots L I) ≤ cap I.card :=
  capacity_on L (onSlots L I) I (fun Y _ => h Y) le_rfl

end Lower28
