module
public import Lower28.Pencil

@[expose] public section
namespace Lower28.Pencil

open scoped BigOperators

private theorem mem_onSlots_iff {C : Code} {S : Slots} {Y : Rect} :
    Y ∈ onSlots C S ↔ hits (C Y) ⊆ S := by
  constructor
  · intro h i hi
    by_contra hout
    exact (Finset.mem_filter.mp hi).2 (h i hout)
  · intro h i hout
    by_contra hi
    exact hout (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))

/-- After deleting the four active slots, each test outside the exceptional
line contributes at least seven to the total weight. -/
theorem exterior_count (hs : ExteriorSeven) (F : FourCase) (S : Slots)
    (h : onSlots F.C S ≤ pure F.u) (hi : F.active ⊆ S) :
    14 * (2 ^ dim (onSlots F.C S) - 2) ≤ (S.card - 4) * 2 ^ dim (onSlots F.C S) := by
  classical
  let U := onSlots F.C S
  letI : Fintype U := Fintype.ofFinite U
  let D : Code := LinearMap.pi fun i =>
    if i ∈ F.active then 0 else (LinearMap.proj i).comp F.C
  have supp (Y : Rect) : hits (D Y) = hits (F.C Y) \ F.active := by
    ext i
    by_cases hm : i ∈ F.active <;> simp [D, hits, hm]
  have supported : U ≤ onSlots D (S \ F.active) := by
    intro Y hY
    apply mem_onSlots_iff.mpr
    rw [supp]
    exact Finset.sdiff_subset_sdiff_left F.active (mem_onSlots_iff.mp hY)
  let Z : U := ⟨lineMap F.u F.v, mem_onSlots_iff.mpr hi⟩
  let E : Finset U := {0, Z}
  have hz : Z ≠ 0 := fun he => F.test_ne_zero (congrArg Subtype.val he)
  have hE : E.card = 2 := by simp [E, Ne.symm hz]
  have lower (Y : U) (hY : Y ∈ Eᶜ) : 7 ≤ wt (D Y) := by
    have hy : Y ≠ 0 ∧ Y ≠ Z := by simpa [E] using hY
    rw [wt, supp]
    exact hs F Y (h Y.property) (fun e => hy.1 (Subtype.ext e))
      (fun e => hy.2 (Subtype.ext e))
  have total : Eᶜ.card * 7 ≤ ∑ Y : U, wt (D Y) := calc
    _ = ∑ _Y ∈ Eᶜ, 7 := by simp
    _ ≤ ∑ Y ∈ Eᶜ, wt (D Y) := Finset.sum_le_sum lower
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  obtain ⟨a, ha, hsum⟩ := weight_total D U (S \ F.active) supported
  rw [Finset.card_compl, hE, CapacityProof.card_subcode] at total
  rw [Finset.card_sdiff_of_subset hi, F.card_active] at ha
  rw [CapacityProof.card_subcode] at hsum
  have upper := Nat.mul_le_mul_right (2 ^ dim U) ha
  change 14 * (2 ^ dim U - 2) ≤ (S.card - 4) * 2 ^ dim U
  omega

/-- Size bounds for a subcode contained in a pure space, with a weight-four
witness when two dimensions fit on eleven slots. -/
theorem pure_cap (H : Facts) (hs : ExteriorSeven) {A : Labels} {B C : Code}
    (ht : Identities A B C) {u : Vec} (hu : u ≠ 0) (S : Slots)
    (h : onSlots C S ≤ pure u) :
    let d := dim (onSlots C S)
    d ≤ 4 ∧ (2 ≤ d → 11 ≤ S.card) ∧ (3 ≤ d → 14 ≤ S.card) ∧
      (4 ≤ d → 15 ≤ S.card) ∧ (2 ≤ d → S.card ≤ 11 →
        ∃ v, wt (C (lineMap u v)) = 4 ∧ hits (C (lineMap u v)) ⊆ S) := by
  dsimp only
  set d := dim (onSlots C S)
  have hd : d ≤ 4 := calc
    d ≤ dim (pure u) := Submodule.finrank_mono h
    _ = 4 := pure_dim hu
  refine ⟨hd, ?_⟩
  by_cases four : ∃ v, wt (C (lineMap u v)) = 4 ∧ hits (C (lineMap u v)) ⊆ S
  · obtain ⟨v, hw, hv⟩ := four
    let F : FourCase := ⟨A, B, C, u, v, ht, hw, line_one_of_cube ht H.cube,
      line_one_of_cube (transpose_identities ht) H.cube⟩
    have count : 14 * (2 ^ d - 2) ≤ (S.card - 4) * 2 ^ d := exterior_count hs F S h hv
    refine ⟨?_, ?_, ?_, fun _ _ => ⟨v, hw, hv⟩⟩ <;> intro hlo <;>
      interval_cases d <;> norm_num at count <;> omega
  · have dist : distanceOn C (onSlots C S) := by
      intro Y hY hn
      rcases H.gap ht u Y (h hY) hn with hw | hw
      · obtain ⟨v, rfl⟩ := h hY
        exact (four ⟨v, hw, mem_onSlots_iff.mp hY⟩).elim
      · exact hw
    obtain ⟨a, ha, count, _⟩ := CapacityProof.plotkin C (onSlots C S) S dist le_rfl
    change 16 * (2 ^ d - 1) ≤ a * 2 ^ d at count
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hlo <;>
      interval_cases d <;> norm_num at count <;> omega

/-- At length eleven an independent test fills the seven exterior slots and
hits two of the four active slots. -/
theorem eleven_weights (hs : ExteriorSeven) (F : FourCase) (S : Slots)
    (h : onSlots F.C S ≤ pure F.u) (hd : 2 ≤ dim (onSlots F.C S))
    (hn : S.card = 11) (hi : F.active ⊆ S)
    (he : ∀ (G : FourCase) (Y : Rect), Y ∈ pure G.u →
      (hits (G.C Y) \ G.active).card = 7 → wt (G.C Y) = 9) :
    ∃ W ∈ pure F.u, hits (F.C W) \ F.active = S \ F.active ∧
      (hits (F.C W) ∩ F.active).card = 2 := by
  let Z : onSlots F.C S := ⟨lineMap F.u F.v, mem_onSlots_iff.mpr hi⟩
  have hz : Z ≠ 0 := fun e => F.test_ne_zero (congrArg Subtype.val e)
  obtain ⟨W, hind⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := K) hd hz
  have hW := h W.property
  have hzero : (W : Rect) ≠ 0 := fun e => hind.ne_zero 1 (Subtype.ext e)
  have hne : (W : Rect) ≠ lineMap F.u F.v := fun e =>
    (hind.injective.ne (by decide : (1 : Fin 2) ≠ 0)) (Subtype.ext e)
  have hseven := hs F W hW hzero hne
  have hsub : hits (F.C W) \ F.active ⊆ S \ F.active :=
    Finset.sdiff_subset_sdiff_left F.active (mem_onSlots_iff.mp W.property)
  have hlen : (S \ F.active).card = 7 := by rw [Finset.card_sdiff_of_subset hi, hn, F.card_active]
  have hfill := Finset.eq_of_subset_of_card_le hsub (by rwa [hlen])
  have hout : (hits (F.C W) \ F.active).card = 7 := by rw [hfill, hlen]
  have hw := he F W hW hout
  unfold wt at hw
  have hsplit := Finset.card_sdiff_add_card_inter (hits (F.C W)) F.active
  exact ⟨W, hW, hfill, by omega⟩

end Lower28.Pencil
