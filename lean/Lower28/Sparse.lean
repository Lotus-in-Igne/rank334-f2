module
public import Lower28.Substitute
public import Lower28.Simplex

@[expose] public section

namespace Lower28

private lemma short_dim_zero {C : Code} {k : ℕ}
    (hmin : ∀ Z ≠ 0, k ≤ wt (C Z)) {I : Slots} (hi : I.card < k)
    (T : Submodule K Rect) : dim (onSlots C I ⊓ T) = 0 := by
  have he : onSlots C I = ⊥ := by
    apply bot_unique
    intro Z hZ
    change Z = 0
    by_contra hn
    have hsub : hits (C Z) ⊆ I := by
      intro i hm
      by_contra hout
      exact (Finset.mem_filter.mp hm).2 (hZ i hout)
    exact (not_le.mpr hi) ((hmin Z hn).trans (Finset.card_le_card hsub))
  rw [he, bot_inf_eq, dim, finrank_bot]

/-- Two silent coordinates on a column cut would leave at most 22 products
after eliminating the three output directions in the column space. -/
theorem line_one_of_full {A : Labels} {B C : Code} (ht : Identities A B C)
    (h : ∀ (J : Slots) (C' : Code) (v : Wide), v ≠ 0 →
      Minor A B C' J ⊤ (colCut v) → 23 ≤ J.card) : lineOne B := by
  intro v hv S hS
  by_contra! hn
  obtain ⟨I, hIS, hI⟩ := Finset.exists_subset_card_eq (show 2 ≤ S.card by omega)
  have hkill : colCut v ≤ onSlots B Iᶜ := by
    intro Y hY i hi
    exact hS hY i (Finset.notMem_compl.mpr (hIS (Finset.notMem_compl.mp hi)))
  obtain ⟨J, C', hm, hsize⟩ := substitute ht I ⊤ (colCut v) (colSpace v) (Or.inr hkill)
    (fun X _ _ hY _ hZ => tensor_colCut hY hZ X)
  have hzero := short_dim_zero (fun _ hZ => wt_ge_three ht hZ)
    (show I.card < 3 by omega) (colSpace v)
  rw [hzero, hI, dim_colSpace hv] at hsize
  have hlow := h J C' v hv hm
  omega

theorem line_one {A : Labels} {B C : Code} (ht : Identities A B C) (h : CubeBounds) :
    lineOne B :=
  line_one_of_full ht (fun J C' v hv hm =>
    (h A B C' J v hv (colCut v) le_rfl hm).1 (dim_colCut hv).ge)

/-- At weight three the opposite space must fill the column cut of
any nonzero row of the test. All three coordinates then violate the line cap. -/
theorem wt_four {A : Labels} {B C : Code} (ht : Identities A B C)
    (h : lineOne B) {Z : Rect} (hn : Z ≠ 0) : 4 ≤ wt (C Z) := by
  by_contra! hw
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hn
  change Z r ≠ 0 at hr
  let I := hits (C Z)
  have hthree : I.card = 3 := by
    have := wt_ge_three ht hn
    change wt (C Z) = 3
    omega
  have hle : onSlots B Iᶜ ≤ colCut (Z r) := by
    intro Y hY
    apply (mem_widthPlane _ _ Y).mpr
    intro s
    have he := opposite_rows_orthogonal ht hY s r
    exact ⟨he, he⟩
  have hd : dim (colCut (Z r)) ≤ dim (onSlots B Iᶜ) := by
    have := erase_bound B I
    rw [dim_colCut hr]
    omega
  have he := Submodule.eq_of_le_of_finrank_le hle hd
  have := h (Z r) hr I he.ge
  omega

/-- Three silent coordinates on a row cut and four eliminated output
directions would leave at most 20 products on the cut. -/
theorem row_two {A : Labels} {B C : Code} (ht : Identities A B C) (hb : lineOne B)
    (h : RowBounds) : rowTwo A := by
  intro u hu S hS
  by_contra! hn
  obtain ⟨I, hIS, hI⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
  have hkill : rowCut u ≤ aCut A I := fun X hX i hi => hS hX i (hIS hi)
  obtain ⟨J, C', hm, hsize⟩ := substitute ht I (rowCut u) ⊤ (pure u) (Or.inl hkill)
    (fun _ hX Y _ _ hZ => tensor_rowCut hX hZ Y)
  have hzero := short_dim_zero (fun _ hZ => wt_four ht hb hZ)
    (show I.card < 4 by omega) (pure u)
  rw [hzero, hI, pure_dim hu] at hsize
  have hlow := (h A B C' J u hu (rowCut u) le_rfl hb hm).1 (dim_rowCut hu).ge
  omega

end Lower28
