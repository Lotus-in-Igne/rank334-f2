module
public import Lower28.LocalCapacity

@[expose] public section

open scoped BigOperators

namespace Lower28

open CapacityProof

-- Only zero and the exceptional word contribute a deficit against weight eight.
private lemma excess_sum {L : Code} {p : Vec} {U : Submodule K Rect} [Fintype U]
    (hf : planeFew L p) (hp : U ≤ plane p) {Y : Rect}
    (hy : Y ∈ U) (hn : Y ≠ 0) (hw : wt (L Y) < 8) :
    (∑ Z : U, wt (L (Z : Rect))) + 8 + (8 - wt (L Y)) =
      8 * Fintype.card U + ∑ Z : U, (wt (L (Z : Rect)) - 8) := by
  classical
  let E : U := ⟨Y, hy⟩
  have he : E ≠ 0 := by simpa [E] using hn
  have point (Z : U) :
      wt (L (Z : Rect)) + (if Z = 0 then 8 else 0) + (if Z = E then 8 - wt (L Y) else 0) =
        8 + (wt (L (Z : Rect)) - 8) := by
    by_cases hzero : Z = 0
    · subst Z
      simp [wt, hits, Ne.symm he]
    by_cases heq : Z = E
    · subst Z
      simp only [if_neg he, add_zero]
      change wt (L Y) + (8 - wt (L Y)) = 8 + (wt (L Y) - 8)
      omega
    have hmin : 8 ≤ wt (L (Z : Rect)) := by
      by_contra! hlow
      exact heq (Subtype.ext (hf Z (hp Z.property) (by simpa using hzero) hlow Y (hp hy) hn hw))
    simp only [if_neg hzero, if_neg heq, add_zero]
    omega
  have ht := Finset.sum_congr rfl (fun Z (_ : Z ∈ (Finset.univ : Finset U)) => point Z)
  simpa [Finset.sum_add_distrib, mul_comm] using ht

-- Shortening at a hit of the exceptional word restores distance eight.
private lemma regular_shortening {L : Code} {p : Vec} {U : Submodule K Rect} {I : Slots}
    (hf : planeFew L p) (hp : U ≤ plane p) {Y : Rect}
    (hy : Y ∈ U) (hn : Y ≠ 0) (hw : wt (L Y) < 8) {i : Fin 27} (hi : i ∈ hits (L Y)) :
    distanceOn L (onSlots L (I.erase i) ⊓ U) := by
  intro Z hZ hne
  by_contra! hlow
  have he := hf Z (hp hZ.2) hne hlow Y (hp hy) hn hw
  subst Z
  exact (Finset.mem_filter.mp hi).2 (hZ.1 i (Finset.notMem_erase i I))

private lemma cap_le_soft (n : ℕ) : cap n ≤ softCap n := by
  unfold softCap
  split_ifs with h h
  · simp [cap, show n < 8 by omega]
  · subst n
    decide
  · exact le_rfl

/-- In a plane with at most one light word the Plotkin deficit is at most two. -/
lemma capacity_soft (L : Code) (p : Vec) (I : Slots) (h : distance6 L) (hf : planeFew L p) :
    dim (onSlots L I ⊓ plane p) ≤ softCap I.card := by
  refine extend_bound L (plane p) softCap ?_ ?_ I _ inf_le_right inf_le_left
  · intro n hn
    simp (disch := omega) only [softCap, if_neg]
  intro U J hp hs hlen
  by_cases hgood : distanceOn L U
  · exact (capacity_on L U J hgood hs).trans (cap_le_soft J.card)
  unfold distanceOn at hgood
  push Not at hgood
  obtain ⟨Y, hy, hn, hw⟩ := hgood
  have hmin := h Y hn
  rcases hlen with hsmall | h17
  · classical
    letI : Fintype U := Fintype.ofFinite U
    have he := excess_sum hf hp hy hn hw
    obtain ⟨a, ha, ht⟩ := weight_total L U J hs
    rw [card_subcode U] at he ht
    have hu := Nat.mul_le_mul_right (2 ^ dim U) ha
    have bound : (16 - J.card) * 2 ^ dim U ≤ 20 := by
      rw [Nat.sub_mul]
      omega
    have gap : 20 < (16 - J.card) * 2 ^ (softCap J.card + 1) := by
      interval_cases J.card <;> decide
    by_contra! hd
    exact (not_lt_of_ge bound) (gap.trans_le
      (Nat.mul_le_mul_left _ (two_pow_mono (Nat.succ_le_of_lt hd))))
  · have hsub : hits (L Y) ⊆ J := by
      intro i hi
      by_contra hnot
      exact (Finset.mem_filter.mp hi).2 (hs hy i hnot)
    rw [h17]
    exact seventeen L U J (hits (L Y)) hs h17 hsub (by unfold wt at hmin; omega)
      (fun Z _ hz => le_trans (by decide) (h Z hz))
      (fun _ hi => regular_shortening hf hp hy hn hw hi)

-- A word heavier than eight must hit every slot of the light word. Otherwise
-- a shortening of dimension at least three attains the Plotkin bound at length 14.
private lemma covers_light {L : Code} {p : Vec} {U : Submodule K Rect} {I : Slots}
    (hf : planeFew L p) (hp : U ≤ plane p) (hs : U ≤ onSlots L I)
    (hi : I.card = 15) (hd : 4 ≤ dim U) {Y Z : Rect}
    (hy : Y ∈ U) (hn : Y ≠ 0) (hw : wt (L Y) < 8)
    (hz : Z ∈ U) (hheavy : 8 < wt (L Z)) : hits (L Y) ⊆ hits (L Z) := by
  intro i hiy
  by_contra hmiss
  have hm : i ∈ I := by
    by_contra hnot
    exact (Finset.mem_filter.mp hiy).2 (hs hy i hnot)
  have hlen := Finset.card_erase_add_one hm
  let V := onSlots L (I.erase i) ⊓ U
  have hdim : dim U ≤ dim V + 1 := shorten hs i
  have hg : distanceOn L V := regular_shortening hf hp hy hn hw hiy
  obtain ⟨a, ha, hl, he⟩ := plotkin L V (I.erase i) hg inf_le_left
  have hc : 8 ≤ 2 ^ dim V := two_pow_mono (show 3 ≤ dim V by omega)
  have hu := Nat.mul_le_mul_right (2 ^ dim V) (show a ≤ 14 by omega)
  have hmem : Z ∈ V := ⟨mem_shortened (hs hz) (by simpa [hits] using hmiss), hz⟩
  have hne : Z ≠ 0 := by
    intro heq
    simp [heq, wt, hits] at hheavy
  have hwt := he.mp (by omega) Z hmem hne
  omega

private lemma weight_sub_of_subset {L : Code} {Y Z : Rect} (hs : hits (L Y) ⊆ hits (L Z)) :
    wt (L (Z - Y)) + wt (L Y) = wt (L Z) := by
  have binary : ∀ a b : K, (b ≠ 0 → a ≠ 0) → (a - b ≠ 0 ↔ a ≠ 0 ∧ b = 0) := by decide
  have he : hits (L (Z - Y)) = hits (L Z) \ hits (L Y) := by
    ext i
    simp only [hits, map_sub, Pi.sub_apply, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_sdiff, not_not]
    apply binary
    intro hy
    exact (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩))).2
  unfold wt
  rw [he, Finset.card_sdiff_add_card_eq_card hs]

/-- A weight-six word rules out dimension four at length 15. The total excess
over weight eight would be two, yet every heavy word contributes at least four. -/
lemma soft_strict (L : Code) (p : Vec) (I : Slots) (h : distance6 L) (hf : planeFew L p)
    (hs : I.card = 15) {Y : Rect} (hy : Y ∈ onSlots L I ⊓ plane p)
    (hn : Y ≠ 0) (hw : wt (L Y) = 6) : dim (onSlots L I ⊓ plane p) ≤ 3 := by
  classical
  let U := onSlots L I ⊓ plane p
  change dim U ≤ 3
  by_contra! hd
  have hdim : dim U = 4 := by
    have hc := capacity_soft L p I h hf
    rw [hs] at hc
    change dim U ≤ 4 at hc
    omega
  letI : Fintype U := Fintype.ofFinite U
  have hcard : Fintype.card U = 16 := by
    rw [card_subcode U, hdim]
    decide
  have hlow : wt (L Y) < 8 := by omega
  have he := excess_sum (U := U) hf inf_le_right hy hn hlow
  obtain ⟨a, ha, ht⟩ := weight_total L U I inf_le_left
  rw [hcard, hw] at he
  rw [hcard] at ht
  let excess (Z : U) := wt (L (Z : Rect)) - 8
  have htotal : (∑ Z : U, excess Z) = 2 := by
    unfold excess
    omega
  have hzero (Z : U) : excess Z = 0 := by
    by_contra hpos
    have hheavy : 8 < wt (L (Z : Rect)) := by unfold excess at hpos; omega
    have hsub := covers_light (U := U) hf inf_le_right inf_le_left hs hd hy hn hlow
      Z.property hheavy
    have hne : (Z : Rect) ≠ Y := by
      intro heq
      rw [heq, hw] at hheavy
      omega
    have hdiff := weight_sub_of_subset hsub
    have hmin := h ((Z : Rect) - Y) (sub_ne_zero.mpr hne)
    have hle : excess Z ≤ ∑ W : U, excess W :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ Z)
    rw [htotal] at hle
    unfold excess at hle
    omega
  simp [hzero] at htotal

end Lower28
