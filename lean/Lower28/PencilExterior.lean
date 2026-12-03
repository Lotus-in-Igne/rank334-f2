module
public import Lower28.Pencil

@[expose] public section
namespace Lower28.Pencil

open scoped BigOperators

private theorem mem_hits {c : Word} {i : Fin 27} : i ∈ hits c ↔ c i ≠ 0 := by
  simp [hits]

private theorem support_subset {C : Code} {I : Slots} {Y : Rect} (hY : Y ∈ onSlots C I) :
    hits (C Y) ⊆ I := by
  intro i hi
  by_contra hout
  exact (mem_hits.mp hi) (hY i hout)

private theorem four_is_pure (F : FourCase) {Y : Rect} (hY : wt (F.C Y) = 4) :
    ∃ u, Y ∈ pure u := by
  by_contra! h
  have := wt_ge_six_of_nonpure F.ht h
  omega

private theorem four_disjoint (H : Facts) (F : FourCase) {Y Z : Rect}
    (hY : wt (F.C Y) = 4) (hZ : wt (F.C Z) = 4) (hne : Y ≠ Z) :
    Disjoint (hits (F.C Y)) (hits (F.C Z)) := by
  obtain ⟨u, v, rfl⟩ := four_is_pure F hY
  obtain ⟨p, w, rfl⟩ := four_is_pure F hZ
  let E : FourCase := ⟨F.A, F.B, F.C, u, v, F.ht, hY, F.hB, F.hC⟩
  let G : FourCase := ⟨F.A, F.B, F.C, p, w, F.ht, hZ, F.hB, F.hC⟩
  by_cases he : u = p
  · subst p
    have hd := E.exterior_distance H.point (show lineMap u w ∈ pure u from ⟨w, rfl⟩)
      G.test_ne_zero hne.symm
    change 5 ≤ (hits (F.C (lineMap u w)) \ E.active).card at hd
    have hl : (hits (F.C (lineMap u w)) \ E.active).card ≤ wt (F.C (lineMap u w)) :=
      Finset.card_le_card Finset.sdiff_subset
    exact False.elim (by omega)
  · exact light_pure_disjoint F.ht H.cube H.point E.hu G.hu E.hv G.hv he (by omega) (by omega)

/-- A support of at most nine slots contains at most two four-words.
The total weight then bounds the dimension of the shortened code. -/
private theorem nine_slot_dimension (H : Facts) (F : FourCase) {I : Slots} (hI : I.card ≤ 9) :
    dim (onSlots F.C I) ≤ 2 := by
  classical
  let U := onSlots F.C I
  letI : Fintype U := Fintype.ofFinite U
  let S := (Finset.univ : Finset U).erase 0
  let w (X : U) := wt (F.C (X : Rect))
  let T := S.filter (fun X => w X = 4)
  let supp (X : U) := hits (F.C (X : Rect))
  have hfour (X : U) (hX : X ∈ T) : w X = 4 := (Finset.mem_filter.mp hX).2
  have hdis : (T : Set U).PairwiseDisjoint supp :=
    fun X hX Y hY hne => four_disjoint H F (hfour X hX) (hfour Y hY)
      (fun he => hne (Subtype.ext he))
  have hpack : T.card * 4 ≤ I.card := by
    calc
      T.card * 4 = ∑ X ∈ T, (supp X).card := (Finset.sum_const_nat hfour).symm
      _ = (T.biUnion supp).card := (Finset.card_biUnion hdis).symm
      _ ≤ I.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun X _ => support_subset X.prop)
  have hlower (X : U) (hX : X ∈ S) : 6 ≤ w X + if w X = 4 then 2 else 0 := by
    have hn : (X : Rect) ≠ 0 := by simpa [S] using hX
    split_ifs with h
    · omega
    · simp only [add_zero]
      by_cases hp : ∃ u, (X : Rect) ∈ pure u
      · obtain ⟨u, hu⟩ := hp
        exact (by decide : 6 ≤ 8).trans ((H.gap F.ht u X hu hn).resolve_left h)
      · exact wt_ge_six_of_nonpure F.ht (fun u hu => hp ⟨u, hu⟩)
  have hweights : (∑ X ∈ S, w X) = ∑ X : U, w X :=
    Finset.sum_erase _ (by simp [w, wt, hits])
  have hsum := Finset.sum_le_sum hlower
  simp only [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_ite, smul_eq_mul,
    Nat.mul_zero, add_zero, hweights] at hsum
  change S.card * 6 ≤ (∑ X : U, w X) + T.card * 2 at hsum
  obtain ⟨a, ha, htotal⟩ := weight_total F.C U I le_rfl
  change 2 * (∑ X : U, w X) = a * Fintype.card U at htotal
  have hupper := Nat.mul_le_mul_right (Fintype.card U) (ha.trans hI)
  have hcard := CapacityProof.card_subcode U
  have hS : S.card = 2 ^ dim U - 1 := by simp [S, hcard]
  rw [hcard] at htotal hupper
  rw [hS] at hsum
  change dim U ≤ 2
  by_contra! hd
  have := CapacityProof.two_pow_mono (show 3 ≤ dim U by omega)
  omega

/-- Width shortening forces at least six independent right evaluations on
the support of a pure test of weight eight or nine. -/
private theorem square_cut_of_short_pure (H : Facts) (F : FourCase) {W : Rect}
    (hW : W ∈ pure F.u) (h8 : 8 ≤ wt (F.C W)) (h9 : wt (F.C W) ≤ 9) :
    aCut F.A (hits (F.C W)) ≤ rowCut F.u ∧
      12 ≤ wt (F.C W) + Module.finrank K (aCut F.A (hits (F.C W))) := by
  obtain ⟨v, rfl⟩ := hW
  have hv : v ≠ 0 := by
    rintro rfl
    simp [wt, hits] at h8
  let I := hits (F.C (lineMap F.u v))
  let V := onSlots F.B Iᶜ
  change 8 ≤ I.card at h8
  obtain ⟨hA, hV, hrank⟩ := pure_subrank F.ht F.hu hv
  change aCut F.A I ≤ rowCut F.u at hA
  change V ≤ colCut v at hV
  change 18 ≤ I.card + Module.finrank K (aCut F.A I) + dim V at hrank
  have hdim : dim V ≤ 6 := by
    by_contra! hd
    have hshort : dim (onSlots F.C I ⊓ colSpace v) ≤ 2 :=
      (Submodule.finrank_mono inf_le_left).trans (nine_slot_dimension H F h9)
    obtain ⟨J, D, hm, hJ⟩ := substitute F.ht I ⊤ V (colSpace v) (.inr le_rfl)
      (fun X _ _ hY _ hZ => tensor_colCut (hV hY) hZ X)
    rw [dim_colSpace hv] at hJ
    have h18 : J.card ≤ 18 := by omega
    obtain ⟨e⟩ := CubeChart.nonempty hv
    have he : 7 ≤ Module.finrank K (e.pullback V) := by
      rw [e.finrank_pullback hV]
      omega
    have hm' := e.minor hm
    rcases H.planes _ _ _ J _ he hm' h18 with ⟨w, hw, hblock⟩ | ⟨t, ht, hblock⟩
    · obtain ⟨w', hli, hsub⟩ := colBlock_plane e hw hblock
      have := H.six F.ht w' v hli I hsub
      omega
    · have := inner_silents ht H.pair hblock he hm' h18
      have := H.nine (transpose_identities F.ht) t ht
      omega
  exact ⟨hA, by change 12 ≤ I.card + Module.finrank K (aCut F.A I); omega⟩

private def labelForm (F : FourCase) (i : Fin 27) : Module.Dual K (rowCut F.u) where
  toFun := F.label i
  map_add' X Y := by
    change squarePair (F.A i) ((X : Square) + (Y : Square)) = _
    simp [FourCase.label, squarePair, mul_add, Finset.sum_add_distrib]
  map_smul' a X := by
    change squarePair (F.A i) (a • (X : Square)) = _
    simp [FourCase.label, squarePair, mul_left_comm, Finset.mul_sum]

private abbrev labelSpace (F : FourCase) (I : Slots) :=
  ((aCut F.A I).comap (rowCut F.u).subtype).dualAnnihilator

private def exteriorForm (F : FourCase) (I : Slots) (i : ↥(I \ F.active)) : labelSpace F I :=
  ⟨labelForm F i, by
    rw [Submodule.mem_dualAnnihilator]
    intro X hX
    exact hX i (Finset.mem_sdiff.mp i.prop).1⟩

private theorem exteriorForm_ne_zero (H : Facts) (F : FourCase) (I : Slots)
    (i : ↥(I \ F.active)) : exteriorForm F I i ≠ 0 := by
  intro he
  apply (F.labels H.point).1 i (Finset.mem_sdiff.mp i.prop).2
  funext X
  exact congrArg (fun f : labelSpace F I => f.val X) he

private theorem exteriorForm_injective (H : Facts) (F : FourCase) (I : Slots) :
    Function.Injective (exteriorForm F I) := by
  intro i j he
  apply Subtype.ext
  apply (F.labels H.point).2 (Finset.mem_compl.mpr (Finset.mem_sdiff.mp i.prop).2)
    (Finset.mem_compl.mpr (Finset.mem_sdiff.mp j.prop).2)
  funext X
  exact congrArg (fun f : labelSpace F I => f.val X) he

private def exteriorForms (H : Facts) (F : FourCase) (I : Slots) : Finset (labelSpace F I) :=
  (I \ F.active).attach.map ⟨exteriorForm F I, exteriorForm_injective H F I⟩

private theorem exteriorForms_card (H : Facts) (F : FourCase) (I : Slots) :
    (exteriorForms H F I).card = (I \ F.active).card := by
  simp [exteriorForms]

private theorem exteriorForms_subset (H : Facts) (F : FourCase) (I : Slots)
    [Fintype (labelSpace F I)] [DecidableEq (labelSpace F I)] :
    exteriorForms H F I ⊆ (Finset.univ : Finset (labelSpace F I)).erase 0 := by
  intro f hf
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hf
  exact Finset.mem_erase.mpr ⟨exteriorForm_ne_zero H F I i, Finset.mem_univ _⟩

private theorem labelSpace_finrank (F : FourCase) (I : Slots) (hA : aCut F.A I ≤ rowCut F.u) :
    Module.finrank K (aCut F.A I) + Module.finrank K (labelSpace F I) = 6 := by
  simpa only [(Submodule.comapSubtypeEquivOfLe hA).finrank_eq, dim_rowCut F.hu] using
    Subspace.finrank_add_finrank_dualAnnihilator_eq ((aCut F.A I).comap (rowCut F.u).subtype)

private theorem square_cut_upper (H : Facts) (F : FourCase) {I : Slots}
    (hA : aCut F.A I ≤ rowCut F.u) (hI : 6 ≤ (I \ F.active).card) :
    Module.finrank K (aCut F.A I) ≤ 3 := by
  classical
  letI : Fintype (labelSpace F I) := @Fintype.ofFinite _ (Module.finite_of_finite K)
  have hcard := Finset.card_le_card (exteriorForms_subset H F I)
  rw [exteriorForms_card, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Module.card_eq_pow_finrank (K := K), ZMod.card] at hcard
  have hdim := labelSpace_finrank F I hA
  by_contra! h
  have hsmall : Module.finrank K (labelSpace F I) ≤ 2 := by omega
  have := CapacityProof.two_pow_mono hsmall
  omega

private theorem weight_at_least_nine (H : Facts) (F : FourCase) {W : Rect}
    (hW : W ∈ pure F.u) (h8 : 8 ≤ wt (F.C W)) (hext : 6 ≤ (hits (F.C W) \ F.active).card) :
    9 ≤ wt (F.C W) := by
  by_contra! h9
  obtain ⟨hA, hlow⟩ := square_cut_of_short_pure H F hW h8 (by omega)
  have := square_cut_upper H F hA hext
  omega

private theorem punctured_weight (F : FourCase) (W : Rect) :
    wt (F.C W) + wt (F.C (W - lineMap F.u F.v)) =
      4 + 2 * (hits (F.C W) \ F.active).card := by
  let Z := lineMap F.u F.v
  have hunion : hits (F.C W) ∪ hits (F.C (W - Z)) = F.active ∪ hits (F.C W) := by
    ext i
    simp only [FourCase.active, Finset.mem_union, mem_hits, map_sub, Pi.sub_apply]
    exact (show ∀ a b : K, (a ≠ 0 ∨ a - b ≠ 0) ↔ b ≠ 0 ∨ a ≠ 0 by decide) _ _
  have hinter : hits (F.C W) ∩ hits (F.C (W - Z)) = hits (F.C W) \ F.active := by
    ext i
    simp only [FourCase.active, Finset.mem_inter, Finset.mem_sdiff, mem_hits, map_sub,
      Pi.sub_apply, not_not]
    exact (show ∀ a b : K, (a ≠ 0 ∧ a - b ≠ 0) ↔ a ≠ 0 ∧ b = 0 by decide) _ _
  have h := Finset.card_union_add_card_inter (hits (F.C W)) (hits (F.C (W - Z)))
  rw [hunion, hinter] at h
  have hsplit := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_union_left : F.active ⊆ F.active ∪ hits (F.C W))
  rw [Finset.union_sdiff_left, F.card_active] at hsplit
  change (hits (F.C W)).card + (hits (F.C (W - Z))).card = _
  omega

private theorem pair_weights (H : Facts) (F : FourCase) {W : Rect}
    (hw : W ∈ pure F.u) (hn : W ≠ 0) (hd : W ≠ lineMap F.u F.v) :
    9 ≤ wt (F.C W) ∧ 9 ≤ wt (F.C (W - lineMap F.u F.v)) := by
  let Z := lineMap F.u F.v
  have hW' : W - Z ∈ pure F.u := (pure F.u).sub_mem hw ⟨F.v, rfl⟩
  have hn' : W - Z ≠ 0 := sub_ne_zero.mpr hd
  have hd' : W - Z ≠ Z := by
    intro e
    apply hn
    rw [sub_eq_iff_eq_add.mp e]
    funext i j
    exact CharTwo.add_self_eq_zero (Z i j)
  have h8 (Y : Rect) (hy : Y ∈ pure F.u) (h0 : Y ≠ 0) (hne : Y ≠ Z) : 8 ≤ wt (F.C Y) := by
    rcases H.gap F.ht F.u Y hy h0 with h4 | ht
    · have hfar := F.exterior_distance H.point hy h0 hne
      have hle : (hits (F.C Y) \ F.active).card ≤ wt (F.C Y) :=
        Finset.card_le_card Finset.sdiff_subset
      omega
    · exact ht
  have h1 := h8 W hw hn hd
  have h2 := h8 (W - Z) hW' hn' hd'
  have hsum := punctured_weight F W
  change wt (F.C W) + wt (F.C (W - Z)) = _ at hsum
  have h6 : 6 ≤ (hits (F.C W) \ F.active).card := by omega
  have hext : hits (F.C (W - Z)) \ F.active = hits (F.C W) \ F.active := by
    ext i
    change i ∈ hits (F.C (W - Z)) \ hits (F.C Z) ↔ i ∈ hits (F.C W) \ hits (F.C Z)
    simp only [Finset.mem_sdiff, mem_hits, map_sub, Pi.sub_apply, not_not]
    by_cases hi : F.C Z i = 0 <;> simp [hi]
  exact ⟨weight_at_least_nine H F hw h1 h6, weight_at_least_nine H F hW' h2 (hext ▸ h6)⟩

theorem exterior_seven (H : Facts) : ExteriorSeven := by
  intro F W hw hn hd
  obtain ⟨h1, h2⟩ := pair_weights H F hw hn hd
  have := punctured_weight F W
  omega

theorem exterior_seven_exact (H : Facts) (F : FourCase) (W : Rect) (hw : W ∈ pure F.u)
    (hcard : (hits (F.C W) \ F.active).card = 7) :
    wt (F.C W) = 9 ∧ Module.finrank K (aCut F.A (hits (F.C W))) = 3 := by
  have hn : W ≠ 0 := by
    rintro rfl
    simp [hits] at hcard
  have hd : W ≠ lineMap F.u F.v := by
    intro he
    rw [he] at hcard
    change (F.active \ F.active).card = 7 at hcard
    simp at hcard
  obtain ⟨h1, h2⟩ := pair_weights H F hw hn hd
  have hsum := punctured_weight F W
  have h9 : wt (F.C W) = 9 := by omega
  obtain ⟨hA, hlower⟩ := square_cut_of_short_pure H F hw (by omega) h9.le
  have hupper := square_cut_upper H F hA (by omega)
  exact ⟨h9, by omega⟩

/-- The seven exterior labels are all the nonzero forms on a
three-dimensional quotient of the row cut. -/
theorem exterior_seven_label_sum (H : Facts) (F : FourCase) (W : Rect) (hw : W ∈ pure F.u)
    (hcard : (hits (F.C W) \ F.active).card = 7) :
    ∀ X ∈ rowCut F.u, ∑ i ∈ hits (F.C W) \ F.active, squarePair (F.A i) X = 0 := by
  classical
  intro X hX
  let I := hits (F.C W)
  change (I \ F.active).card = 7 at hcard
  obtain ⟨h9, hrank⟩ := exterior_seven_exact H F W hw hcard
  obtain ⟨hA, _⟩ := square_cut_of_short_pure H F hw (by omega) h9.le
  have hdim := labelSpace_finrank F I hA
  change Module.finrank K (aCut F.A I) = 3 at hrank
  have h3 : Module.finrank K (labelSpace F I) = 3 := by omega
  letI : Fintype (labelSpace F I) := @Fintype.ofFinite _ (Module.finite_of_finite K)
  have he : exteriorForms H F I = (Finset.univ : Finset (labelSpace F I)).erase 0 := by
    apply Finset.eq_of_subset_of_card_le (exteriorForms_subset H F I)
    rw [exteriorForms_card, hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Module.card_eq_pow_finrank (K := K), ZMod.card, h3]
    decide
  let e : Vec ≃ₗ[K] labelSpace F I := (Module.finBasisOfFinrankEq K _ h3).equivFun.symm
  let eval : labelSpace F I →ₗ[K] K :=
    (Module.Dual.eval K (rowCut F.u) ⟨X, hX⟩).comp (labelSpace F I).subtype
  have hvec : (∑ x : Vec, x) = 0 := by decide +kernel
  calc
    _ = ∑ i ∈ (I \ F.active).attach, squarePair (F.A i) X :=
      (Finset.sum_attach _ (fun i => squarePair (F.A i) X)).symm
    _ = ∑ f ∈ exteriorForms H F I, eval f := by
      rw [exteriorForms, Finset.sum_map]
      rfl
    _ = ∑ f : labelSpace F I, eval f := by
      rw [he]
      exact Finset.sum_erase _ (map_zero eval)
    _ = ∑ x : Vec, eval (e x) := (Equiv.sum_comp e.toEquiv eval).symm
    _ = 0 := by
      change (∑ x : Vec, (eval.comp e.toLinearMap) x) = 0
      rw [← map_sum, hvec, map_zero]

end Lower28.Pencil
