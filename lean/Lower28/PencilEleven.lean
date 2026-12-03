module
public import Lower28.Pencil

@[expose] public section
namespace Lower28.Pencil

open scoped BigOperators

theorem no_joint_eleven (H : Facts) (F : FourCase) (S : Slots)
    (hi : F.active ⊆ S) (hn : S.card = 11)
    (hw : ∃ W ∈ pure F.u, hits (F.C W) \ F.active = S \ F.active)
    (G : FourCase) (hc : G.C = F.B) (hj : G.active ⊆ S)
    (hy : ∃ Y ∈ pure G.u, hits (G.C Y) \ G.active = S \ G.active ∧
      (hits (G.C Y) ∩ G.active).card = 2)
    (hsum : ∀ W ∈ pure F.u, (hits (F.C W) \ F.active).card = 7 →
      ∀ X ∈ rowCut F.u, ∑ i ∈ hits (F.C W) \ F.active, squarePair (F.A i) X = 0) :
    False := by
  have hoverlap : (F.active ∩ G.active).card ≤ 1 := by
    have hweight : wt (F.B (lineMap G.u G.v)) ≤ 5 := by
      rw [← hc, G.hw]
      decide
    have h := light_cross_card_of_four F.ht H.cube H.point F.hu G.hu F.hv G.hv F.hw hweight
    rw [← hc] at h
    change (F.active ∩ G.active).card = _ at h
    rw [h]
    split <;> decide
  let T := S \ F.active
  have hT : T.card = 7 := by
    change (S \ F.active).card = 7
    rw [Finset.card_sdiff_of_subset hi, hn, F.card_active]
  obtain ⟨W, hW, hWT⟩ := hw
  change hits (F.C W) \ F.active = T at hWT
  have htotal (X : rowCut F.u) : ∑ i ∈ T, F.label i X = 0 := by
    have h := hsum W hW (hWT.symm ▸ hT) X X.property
    simpa only [hWT, FourCase.label] using h
  have hinter (V : Rect) (X : rowCut F.u) :
      ∑ i ∈ T ∩ hits (F.B V), F.label i X = 0 := by
    have hone : ∀ a : K, a ≠ 0 → a = 1 := by decide
    have hmem (i : Fin 27) :
        i ∈ T ∩ hits (F.B V) ↔ (F.C W i ≠ 0 ∧ i ∉ F.active) ∧ F.B V i ≠ 0 := by
      rw [← hWT]
      simp [hits]
    calc
      _ = ∑ i ∈ T ∩ hits (F.B V), squarePair (F.A i) X * F.B V i * F.C W i := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨⟨hiC, _⟩, hiB⟩ := (hmem i).mp hi
        simp [FourCase.label, hone _ hiB, hone _ hiC]
      _ = ∑ i, squarePair (F.A i) X * F.B V i * F.C W i := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        by_cases ha : i ∈ F.active
        · simp [(F.active_iff H.point i).mp ha X X.property]
        by_cases hb : F.B V i = 0
        · simp [hb]
        have hz : F.C W i = 0 := by
          by_contra hz
          exact hi ((hmem i).mpr ⟨⟨hz, ha⟩, hb⟩)
        simp [hz]
      _ = tensor X V W := minor_of_identities F.ht X Submodule.mem_top V Submodule.mem_top W
      _ = 0 := tensor_rowCut X.property hW V
  obtain ⟨Y, _, hYS, hYcard⟩ := hy
  rw [hc] at hYS hYcard
  let R := hits (F.B Y)
  let D := T \ R
  change R \ G.active = S \ G.active at hYS
  change (R ∩ G.active).card = 2 at hYcard
  have hmissing : S \ R = G.active \ R := by
    apply Finset.Subset.antisymm
    · intro i hi
      obtain ⟨hiS, hiR⟩ := Finset.mem_sdiff.mp hi
      refine Finset.mem_sdiff.mpr ⟨?_, hiR⟩
      by_contra hiG
      have h : i ∈ R \ G.active := by
        rw [hYS]
        exact Finset.mem_sdiff.mpr ⟨hiS, hiG⟩
      exact hiR (Finset.mem_sdiff.mp h).1
    · exact Finset.sdiff_subset_sdiff_left _ hj
  have hDcard : D.card = 1 ∨ D.card = 2 := by
    have hM : (G.active \ R).card = 2 := by
      rw [Finset.card_sdiff, hYcard, G.card_active]
    have hle : (F.active ∩ (G.active \ R)).card ≤ 1 :=
      (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset)).trans hoverlap
    have he : D.card = 2 - (F.active ∩ (G.active \ R)).card := by
      change ((S \ F.active) \ R).card = _
      rw [sdiff_right_comm, hmissing, Finset.card_sdiff, hM]
    omega
  have hzero (X : rowCut F.u) : ∑ i ∈ D, F.label i X = 0 := by
    have hR : ∑ i ∈ T ∩ R, F.label i X = 0 := hinter Y X
    simpa only [Finset.sdiff_inter_self_left, hR, add_zero, htotal X] using
      (Finset.sum_sdiff (f := fun i => F.label i X) (Finset.inter_subset_left : T ∩ R ⊆ T))
  have hDexterior : D ⊆ F.exterior := by
    intro i hi
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
  obtain ⟨hnonzero, hinj⟩ := F.labels H.point
  rcases hDcard with hDcard | hDcard
  · obtain ⟨i, he⟩ := Finset.card_eq_one.mp hDcard
    have hi : i ∈ F.exterior := hDexterior (by simp [he])
    apply hnonzero i (Finset.mem_compl.mp hi)
    funext X
    simpa [he] using hzero X
  · obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp hDcard
    have hi : i ∈ F.exterior := hDexterior (by simp [he])
    have hjExt : j ∈ F.exterior := hDexterior (by simp [he])
    apply hij (hinj hi hjExt ?_)
    funext X
    have h : F.label i X + F.label j X = 0 := by
      simpa [he, hij] using hzero X
    exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)

end Lower28.Pencil
