module
public import Lower28.MarkedFull
public import Lower28.GlobalLight

@[expose] public section

open scoped BigOperators

namespace Lower28.FourTen

variable {A : Labels} {B C : Code}

private theorem support_subset {I : Slots} {Z : Rect} (hZ : Z ∈ onSlots C I) :
    hits (C Z) ⊆ I := by
  intro i hi
  by_contra hout
  exact (Finset.mem_filter.mp hi).2 (hZ i hout)

private theorem nonzero_of_weight {Z : Rect} (h : 0 < wt (C Z)) : Z ≠ 0 := by
  rintro rfl
  simp [wt, hits] at h

private theorem pure_of_lt_six (ht : Identities A B C) {Z : Rect} (hw : wt (C Z) < 6) :
    ∃ u, Z ∈ pure u := by
  by_contra! hn
  exact (not_le_of_gt hw) (wt_ge_six_of_nonpure ht hn)

private theorem pure_le_six (ht : Identities A B C) (hB : lineOne B)
    (point : CubePoint) (hp : MarkedRowPoint) {u : Vec} {v : Wide}
    (hn : lineMap u v ≠ 0) (hw : wt (C (lineMap u v)) ≤ 6) :
    wt (C (lineMap u v)) = 4 := by
  rcases (MarkedFull.light_cases ht hB point hp hn (by omega)).2.2 with h | h
  · exact h.1
  · have : wt (C (lineMap u v)) = 7 := h.1
    omega

private theorem weight_cases (ht : Identities A B C) (cube : Cube23)
    (point : CubePoint) (hp : MarkedRowPoint) {Z : Rect} (hn : Z ≠ 0) :
    wt (C Z) = 4 ∨ 6 ≤ wt (C Z) := by
  by_cases hw : 6 ≤ wt (C Z)
  · exact Or.inr hw
  obtain ⟨u, v, rfl⟩ := pure_of_lt_six ht (lt_of_not_ge hw)
  exact Or.inl (pure_le_six ht (line_one_of_cube ht cube) point hp hn (by omega))

private theorem four_disjoint (ht : Identities A B C) (cube : Cube23)
    (point : CubePoint) (hp : MarkedRowPoint) {Z W : Rect}
    (hz : wt (C Z) = 4) (hw : wt (C W) = 4) (hne : Z ≠ W) :
    Disjoint (hits (C Z)) (hits (C W)) := by
  obtain ⟨u, v, rfl⟩ := pure_of_lt_six ht (show wt (C Z) < 6 by omega)
  obtain ⟨p, w, rfl⟩ := pure_of_lt_six ht (show wt (C W) < 6 by omega)
  have factors {a : Vec} {b : Wide} (hn : lineMap a b ≠ 0) : a ≠ 0 ∧ b ≠ 0 :=
    ⟨fun he => hn (by ext; simp [he, lineMap]), fun he => hn (by rw [he, map_zero])⟩
  have hnZ := nonzero_of_weight (show 0 < wt (C (lineMap u v)) by omega)
  have hnW := nonzero_of_weight (show 0 < wt (C (lineMap p w)) by omega)
  by_cases he : u = p
  · subst p
    have hfar := MarkedFull.four_exterior_distance ht (line_one_of_cube ht cube) point hp hz
      (show lineMap u w ∈ pure u from ⟨w, rfl⟩) hnW hne.symm
    have hle : (hits (C (lineMap u w)) \ hits (C (lineMap u v))).card ≤ wt (C (lineMap u w)) :=
      Finset.card_le_card Finset.sdiff_subset
    omega
  · exact light_pure_disjoint ht cube point (factors hnZ).1 (factors hnW).1
      (factors hnZ).2 (factors hnW).2 he (by omega) (by omega)

/-- Each weight-four word uses four slots of its own. -/
private theorem four_packing (ht : Identities A B C) (cube : Cube23)
    (point : CubePoint) (hp : MarkedRowPoint) {I : Slots} (S : Finset (onSlots C I))
    (hw : ∀ X ∈ S, wt (C (X : Rect)) = 4) : S.card * 4 ≤ I.card := by
  classical
  let supp (X : onSlots C I) := hits (C (X : Rect))
  have hd : (S : Set (onSlots C I)).PairwiseDisjoint supp :=
    fun X hX Y hY hne => four_disjoint ht cube point hp (hw X hX) (hw Y hY)
      (fun he => hne (Subtype.ext he))
  calc
    S.card * 4 = ∑ X ∈ S, (supp X).card := (Finset.sum_const_nat hw).symm
    _ = (S.biUnion supp).card := (Finset.card_biUnion hd).symm
    _ ≤ I.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun X _ => support_subset X.prop)

/-- Count nonzero words at a target weight of six or seven. Only the
weight-four and weight-six classes can contribute a deficit. -/
private theorem weight_budget {I : Slots} {n d k : ℕ} (hi : I.card ≤ n) (hd : d ≤ 7)
    (hw : ∀ Z : Rect, Z ≠ 0 → wt (C Z) = 4 ∨ 6 ≤ wt (C Z))
    (hdef : ∀ S : Finset (onSlots C I),
      (S.filter (fun X : onSlots C I => wt (C (X : Rect)) = 4)).card * (d - 4) +
      (S.filter (fun X : onSlots C I => wt (C (X : Rect)) = 6)).card * (d - 6) ≤ k) :
    2 * ((2 ^ dim (onSlots C I) - 1) * d) ≤ n * 2 ^ dim (onSlots C I) + 2 * k := by
  classical
  let U := onSlots C I
  letI : Fintype U := Fintype.ofFinite U
  let S := (Finset.univ : Finset U).erase 0
  let w (X : U) := wt (C (X : Rect))
  have lower (X : U) (hX : X ∈ S) :
      d ≤ w X + (if w X = 4 then d - 4 else 0) + (if w X = 6 then d - 6 else 0) := by
    have hx : w X = 4 ∨ 6 ≤ w X := hw X (by simpa [S] using hX)
    split_ifs <;> omega
  have hsum : (∑ X ∈ S, w X) = ∑ X : U, w X := Finset.sum_erase _ (by simp [w, wt, hits])
  have hlow := Finset.sum_le_sum lower
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_eq_mul,
    Nat.mul_zero, add_zero, hsum] at hlow
  have hdeficit : (S.filter (fun X => w X = 4)).card * (d - 4) +
      (S.filter (fun X => w X = 6)).card * (d - 6) ≤ k := hdef S
  obtain ⟨a, ha, ht⟩ := weight_total C U I le_rfl
  change 2 * (∑ X : U, w X) = a * Fintype.card U at ht
  have hupper := Nat.mul_le_mul_right (Fintype.card U) (ha.trans hi)
  have hcard := CapacityProof.card_subcode U
  have hsize : S.card = Fintype.card U - 1 := by simp [S]
  rw [hsize, hcard] at hlow
  rw [hcard] at ht hupper
  change 2 * ((2 ^ dim U - 1) * d) ≤ n * 2 ^ dim U + 2 * k
  omega

private theorem seven_slots (ht : Identities A B C) (cube : Cube23)
    (point : CubePoint) (hp : MarkedRowPoint) {I : Slots} (hi : I.card = 7) :
    dim (onSlots C I) ≤ 1 := by
  have h := weight_budget (C := C) (d := 6) (k := 2) hi.le (by decide)
    (fun _ => weight_cases ht cube point hp) (by
      intro S
      have hf := four_packing ht cube point hp (S.filter (fun X : onSlots C I => wt (C X) = 4))
        (fun _ hX => (Finset.mem_filter.mp hX).2)
      omega)
  by_contra! hd
  have : 4 ≤ 2 ^ dim (onSlots C I) := CapacityProof.two_pow_mono (show 2 ≤ _ by omega)
  omega

/-- At most six coordinates vanish on a width plane, even in the presence of four-words. -/
theorem plane_six_four (ht : Identities A B C) (cube : Cube23) (point : CubePoint)
    (pair : PairBounds) (hp : MarkedRowPoint) : planeSix B := by
  intro v w hvw S hS
  by_contra! hn
  obtain ⟨I, hIS, hI⟩ := Finset.exists_subset_card_eq (show 7 ≤ S.card by omega)
  have hkill : widthPlane v w ≤ onSlots B Iᶜ := by
    intro Y hY i hi
    exact hS hY i (Finset.notMem_compl.mpr (hIS (Finset.notMem_compl.mp hi)))
  exact width_plane_seven_impossible ht pair hvw hI hkill (seven_slots ht cube point hp hI)

/-- Clearing one coordinate outside two shared sites adds a third common
silent site. The modified code still satisfies the two-site line bound. -/
private theorem width_intersection_one (hline : lineOne B) {a b c d : Wide} {I J : Slots}
    (hI : widthPlane a b ≤ onSlots B Iᶜ) (hJ : widthPlane c d ≤ onSlots B Jᶜ)
    (hne : widthPlane a b ≠ widthPlane c d) : (I ∩ J).card ≤ 1 := by
  by_contra! h
  obtain ⟨S, hS, hs⟩ := Finset.exists_subset_card_eq (show 2 ≤ (I ∩ J).card by omega)
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (Finset.univ : Slots).card by simp [hs])
  let D : Code := LinearMap.pi fun j => if j = k then 0 else (LinearMap.proj j).comp B
  have hD (Y : Rect) (j : Fin 27) : D Y j = if j = k then 0 else B Y j := by
    by_cases he : j = k <;> simp [D, he]
  have hlineD : widthLineCap2 D := by
    intro v hv T hT
    have hcut : colCut v ≤ onSlots B (T.erase k)ᶜ := by
      intro Y hY j hj
      obtain ⟨hjk, hjT⟩ := Finset.mem_erase.mp (Finset.notMem_compl.mp hj)
      have hy (r : Fin 3) : dotProduct v (Y r) = 0 :=
        (dotProduct_comm _ _).trans (((mem_widthPlane v v Y).mp hY r).1)
      simpa [hD, hjk] using hT Y hy j (Finset.notMem_compl.mpr hjT)
    have hdrop : T.card - 1 ≤ (T.erase k).card := Finset.pred_card_le_card_erase
    have := hline v hv (T.erase k) hcut
    omega
  have extend_sites {P : Submodule K Rect} {T : Slots} (hPT : P ≤ onSlots B Tᶜ) (hST : S ⊆ T) :
      P ≤ onSlots D (insert k S)ᶜ := by
    intro Y hY j hj
    by_cases he : j = k
    · simp [hD, he]
    · have hjS := (Finset.mem_insert.mp (Finset.notMem_compl.mp hj)).resolve_left he
      simpa [hD, he] using hPT hY j (Finset.notMem_compl.mpr (hST hjS))
  have bound := width_intersection hlineD (extend_sites hI (hS.trans Finset.inter_subset_left))
    (extend_sites hJ (hS.trans Finset.inter_subset_right)) hne
  rw [Finset.inter_self, Finset.card_insert_of_notMem hk, hs] at bound
  omega

/-- Two shared slots determine a weight-six word. -/
theorem six_overlap_two (ht : Identities A B C) (cube : Cube23) (point : CubePoint)
    (pair : PairBounds) (hp : MarkedRowPoint) {Z W : Rect}
    (hz : wt (C Z) = 6) (hw : wt (C W) = 6)
    (hinter : 2 ≤ (hits (C Z) ∩ hits (C W)).card) : Z = W := by
  have hline := line_one_of_cube ht cube
  have nonpure {Y : Rect} (hy : wt (C Y) = 6) : ∀ u, Y ∉ pure u := by
    rintro u ⟨v, rfl⟩
    have hn := nonzero_of_weight (show 0 < wt (C (lineMap u v)) by omega)
    have := pure_le_six ht hline point hp hn hy.le
    omega
  obtain ⟨a, b, hab, hZ⟩ := tight_width ht (nonpure hz) hz
  obtain ⟨c, d, _, hW⟩ := tight_width ht (nonpure hw) hw
  have he : widthPlane a b = widthPlane c d := by
    by_contra hn
    have := width_intersection_one hline hZ hW hn
    omega
  have hu : (hits (C Z) ∪ hits (C W)).card ≤ 6 := by
    apply plane_six_four ht cube point pair hp a b hab
    intro Y hY i hi
    rcases Finset.mem_union.mp (Finset.notMem_compl.mp hi) with h | h
    · exact hZ hY i (Finset.notMem_compl.mpr h)
    · exact hW (he ▸ hY) i (Finset.notMem_compl.mpr h)
  have hs : hits (C Z) = hits (C W) :=
    (Finset.eq_of_subset_of_card_le Finset.subset_union_left (hu.trans hz.ge)).trans
      (Finset.eq_of_subset_of_card_le Finset.subset_union_right (hu.trans hw.ge)).symm
  have hcode : C Z = C W := by
    funext i
    have hi := Finset.ext_iff.mp hs i
    simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact (show ∀ x y : K, (x ≠ 0 ↔ y ≠ 0) → x = y by decide) _ _ hi
  by_contra hn
  have := wt_four ht hline (sub_ne_zero.mpr hn)
  simp [map_sub, hcode, wt, hits] at this

/-- On ten slots there are at most two four-words and one six-word.
In dimension three the seven nonzero words would weigh at least 42 in total. -/
private theorem ten_slots (ht : Identities A B C) (cube : Cube23) (point : CubePoint)
    (pair : PairBounds) (hp : MarkedRowPoint) {I : Slots} (hi : I.card = 10) :
    dim (onSlots C I) ≤ 2 := by
  have h := weight_budget (C := C) (d := 7) (k := 7) hi.le (by decide)
    (fun _ => weight_cases ht cube point hp) (by
      intro S
      let F := S.filter (fun X : onSlots C I => wt (C X) = 4)
      let G := S.filter (fun X : onSlots C I => wt (C X) = 6)
      have hf := four_packing ht cube point hp F (fun _ hX => (Finset.mem_filter.mp hX).2)
      have hg : G.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro X hX Y hY
        have hx : wt (C (X : Rect)) = 6 := (Finset.mem_filter.mp hX).2
        have hy : wt (C (Y : Rect)) = 6 := (Finset.mem_filter.mp hY).2
        apply Subtype.ext
        apply six_overlap_two ht cube point pair hp hx hy
        have hu := Finset.card_le_card
          (Finset.union_subset (support_subset X.prop) (support_subset Y.prop))
        have hs := Finset.card_union_add_card_inter (hits (C (X : Rect))) (hits (C (Y : Rect)))
        change _ + _ = wt (C (X : Rect)) + wt (C (Y : Rect)) at hs
        omega
      change F.card * (7 - 4) + G.card * (7 - 6) ≤ 7
      omega)
  by_contra! hd
  have : 8 ≤ 2 ^ dim (onSlots C I) := CapacityProof.two_pow_mono (show 3 ≤ _ by omega)
  omega

/-- A ten-site subset of a silent fibre would retain at least three dimensions. -/
theorem silent_nine_four (ht : Identities A B C) (cube : Cube23) (point : CubePoint)
    (pair : PairBounds) (hp : MarkedRowPoint) :
    ∀ p : Vec, p ≠ 0 → (fibre (project A p) 0).card ≤ 9 := by
  intro p hn
  let I := fibre (project A p) 0
  have hd := fibre_bound_any (v := 0) hn (ht p)
  rw [onSlots_silent hn (ht p), show dim (⊥ : Submodule K Rect) = 0 from finrank_bot K Rect,
    add_zero] at hd
  change I.card ≤ 7 + dim (onSlots C I ⊓ plane p) at hd
  change I.card ≤ 9
  by_contra! h
  obtain ⟨J, hJI, hj⟩ := Finset.exists_subset_card_eq (show 10 ≤ I.card by omega)
  have hshort := dim_le_card_add C (I \ J) (onSlots C I ⊓ plane p) (onSlots C J) (by
    intro Y hY hz i hi
    by_cases hm : i ∈ I
    · exact hz i (Finset.mem_sdiff.mpr ⟨hm, hi⟩)
    · exact hY.1 i hm)
  have hsplit := Finset.card_sdiff_add_card_eq_card hJI
  have hcap := ten_slots ht cube point pair hp hj
  omega

/-- Both alternatives for the cube minor of a pure seven-word violate a slot bound. -/
theorem no_seven (ht : Identities A B C) (cube : Cube23) (point : CubePoint)
    (pair : PairBounds) (hp : MarkedRowPoint) (planes : CubePlanes) :
    ∀ u v, wt (C (lineMap u v)) ≠ 7 := by
  intro u v hw
  have hn := nonzero_of_weight (show 0 < wt (C (lineMap u v)) by omega)
  obtain ⟨hv, hV, hc⟩ := MarkedFull.light_cases ht (line_one_of_cube ht cube) point hp hn hw.le
  rcases hc with ⟨h4, _⟩ | ⟨h7, _, hd, J, D, hm, hJ⟩
  · exact (by decide : (7 : ℕ) ≠ 4) (hw.symm.trans h4)
  let I := hits (C (lineMap u v))
  let V := onSlots B Iᶜ
  change I.card = 7 at h7
  change dim V = 7 at hd
  obtain ⟨e⟩ := CubeChart.nonempty hv
  have he : 7 ≤ Module.finrank K (e.pullback V) := by rw [e.finrank_pullback hV, hd]
  have hm' := e.minor hm
  rcases planes _ _ _ _ _ he hm' hJ with ⟨w, hnw, hW⟩ | ⟨t, hnt, hW⟩
  · obtain ⟨w', hli, hsub⟩ := colBlock_plane e hnw hW
    have := plane_six_four ht cube point pair hp w' v hli I hsub
    omega
  · have := inner_silents hnt pair hW he hm' hJ
    have := silent_nine_four (transpose_identities ht) cube point pair hp t hnt
    omega

end Lower28.FourTen
