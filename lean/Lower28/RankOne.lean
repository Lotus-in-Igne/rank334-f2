module
public import Lower28.Subrank
public import Lower28.Substitute
public import Lower28.Sparse
public import Lower28.Fibre
public import Lower28.Simplex

@[expose] public section

namespace Lower28

/-- On the support of a word of weight at most seven, another nonzero
word or its difference from the first would have weight at most three. -/
private theorem tight_short {C : Code} (h4 : ∀ Y ≠ 0, 4 ≤ wt (C Y))
    {Z : Rect} (hn : Z ≠ 0) (h7 : wt (C Z) ≤ 7) :
    dim (onSlots C (hits (C Z))) ≤ 1 := by
  let I := hits (C Z)
  have hI : 0 < I.card := lt_of_lt_of_le (by decide : 0 < 4) (h4 Z hn)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hI
  have h := dim_le_card_add C {i} (onSlots C I) ⊥ (by
    intro Y hy he
    change Y = 0
    by_contra hn'
    have hdiff : Z - Y ≠ 0 := by
      intro heq
      have eq := sub_eq_zero.mp heq
      exact (Finset.mem_filter.mp hi).2 (eq ▸ he i (by simp))
    have sub : hits (C Y) ⊆ I := by
      intro j hj
      by_contra hj'
      exact (Finset.mem_filter.mp hj).2 (hy j hj')
    have hcomp : hits (C (Z - Y)) ⊆ I \ hits (C Y) := by
      intro j hj
      have hh : C Z j ≠ C Y j := sub_ne_zero.mp (by
        simpa only [map_sub, Pi.sub_apply] using (Finset.mem_filter.mp hj).2)
      have he' : j ∈ I := by
        by_contra hh'
        have hz : C Z j = 0 := by simpa [I, hits] using hh'
        exact hh (hz.trans (hy j hh').symm)
      have bin : ∀ a b : K, a ≠ 0 → b ≠ 0 → a = b := by decide
      exact Finset.mem_sdiff.mpr ⟨he', fun hg =>
        hh (bin _ _ (Finset.mem_filter.mp he').2 (Finset.mem_filter.mp hg).2)⟩
    have htot := Finset.card_sdiff_add_card_eq_card sub
    have hd := Finset.card_le_card hcomp
    have h1 := h4 Y hn'
    have h2 := h4 (Z - Y) hdiff
    change I.card ≤ 7 at h7
    unfold wt at h1 h2
    omega)
  simpa only [Finset.card_singleton, dim, finrank_bot, add_zero] using h

/-- Rank-one tests of weight below eight leave a seven-dimensional cubic
restriction with a formula using at most eighteen products. -/
theorem rank_one_exception {A : Labels} {B C : Code} (ht : Identities A B C)
    (hB : lineOne B) (rows : RowBounds)
    (point : ∀ (C' : Code) (J : Slots) (v : Wide), v ≠ 0 →
      ∀ V ≤ colCut v, Minor A B C' J ⊤ V → 8 ≤ dim V → 21 ≤ J.card)
    {u : Vec} {v : Wide} (hn : lineMap u v ≠ 0) (hw : wt (C (lineMap u v)) < 8) :
    let I := hits (C (lineMap u v))
    let V := onSlots B Iᶜ
    v ≠ 0 ∧ I.card = 7 ∧ dim V = 7 ∧ V ≤ colCut v ∧
      ∃ (J : Slots) (C' : Code), Minor A B C' J ⊤ V ∧ J.card ≤ 18 := by
  have hA := row_two ht hB rows
  have hv : v ≠ 0 := fun he => hn (by rw [he, map_zero])
  have hu : u ≠ 0 := by
    intro he
    apply hn
    ext i j
    simp [lineMap, he]
  let I := hits (C (lineMap u v))
  let U := aCut A I
  let V := onSlots B Iᶜ
  obtain ⟨hu', hv', hsum⟩ := pure_subrank ht hu hv
  change U ≤ rowCut u at hu'
  change V ≤ colCut v at hv'
  change 18 ≤ I.card + Module.finrank K U + dim V at hsum
  have hmin : 4 ≤ I.card := wt_four ht hB hn
  have hd : dim (onSlots C I) ≤ 1 :=
    tight_short (fun _ hy => wt_four ht hB hy) hn (by omega)
  change I.card < 8 at hw
  have ha : Module.finrank K U ≤ 5 := by
    by_contra! hh
    have heq : U = rowCut u := Submodule.eq_of_le_of_finrank_le hu' (by rw [dim_rowCut hu]; omega)
    have := hA u hu I heq.ge
    omega
  have hb : dim V ≤ 8 := by
    by_contra! hh
    have heq : V = colCut v := Submodule.eq_of_le_of_finrank_le hv'
      (show dim (colCut v) ≤ dim V by rw [dim_colCut hv]; omega)
    have := hB v hv I heq.ge
    omega
  have small (T : Submodule K Rect) : dim (onSlots C I ⊓ T) ≤ 1 :=
    le_trans (Submodule.finrank_mono inf_le_left) hd
  obtain ⟨J, C', hj, nj⟩ := substitute ht I ⊤ V (colSpace v) (.inr le_rfl)
    (fun X _ _ hy _ hz => tensor_colCut (hv' hy) hz X)
  rw [dim_colSpace hv] at nj
  have hcj := small (colSpace v)
  have hj8 := point C' J v hv V hv' hj
  have hb' : dim V ≤ 7 := by
    by_contra! hh
    have := hj8 hh
    omega
  obtain ⟨L, C'', hl, nl⟩ := substitute ht I U ⊤ (pure u) (.inl le_rfl)
    (fun _ hx Y _ _ hz => tensor_rowCut (hu' hx) hz Y)
  rw [pure_dim hu] at nl
  have hcl := small (pure u)
  have hr5 := (rows A B C'' L u hu U hu' hB hl).2
  have ha' : Module.finrank K U ≤ 4 := by
    by_contra! hh
    have := hr5 hh
    omega
  change v ≠ 0 ∧ I.card = 7 ∧ dim V = 7 ∧ V ≤ colCut v ∧ _
  exact ⟨hv, by omega, by omega, hv', J, C', hj, by omega⟩

theorem pure_eight_of_minors {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : CubeBounds) (rows : RowBounds) : pureEight C := by
  intro u Z hZ hn
  obtain ⟨v, rfl⟩ := hZ
  by_contra! hw
  have ht' := transpose_identities ht
  have hAT := row_two ht' (line_one ht' cube) rows
  obtain ⟨hv, _, hd, hV, J, C', hj, hcard⟩ := rank_one_exception ht (line_one ht cube) rows
    (fun C' J v hv V hV hm => (cube A B C' J v hv V hV hm).2.1) hn hw
  have := (cube A B C' J v hv _ hV hj).2.2 hd.ge hAT
  omega

end Lower28
