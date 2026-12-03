module
public import Lower28

@[expose] public section

open scoped BigOperators
namespace Lower28

/-- The five-dimensional part of the marked two-row problem. -/
def MarkedRowPoint : Prop :=
  ∀ (A : Labels) (B C : Code) (J : Slots) (u : Vec), u ≠ 0 →
    ∀ U ≤ rowCut u, lineOne B → Minor A B C J U ⊤ →
      5 ≤ Module.finrank K U → 19 ≤ J.card

namespace MarkedFull

private def aForm (a : Square) : Square →ₗ[K] K where
  toFun := squarePair a
  map_add' X Y := by simp [squarePair, mul_add, Finset.sum_add_distrib]
  map_smul' s X := by simp [squarePair, Finset.mul_sum, mul_left_comm]

/-- Killing a single evaluation loses at most one dimension on the input. -/
private theorem cut_one (U : Submodule K Square) (a : Square) :
    Module.finrank K U ≤ Module.finrank K ↥(U ⊓ LinearMap.ker (aForm a)) + 1 := by
  let f := (aForm a).domRestrict U
  have h := f.finrank_range_add_finrank_ker
  have hk : (LinearMap.ker f).map U.subtype = U ⊓ LinearMap.ker (aForm a) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hzero⟩
      exact ⟨⟨x, hx⟩, hzero, rfl⟩
  have hdim := Submodule.finrank_map_subtype_eq U (LinearMap.ker f)
  rw [hk] at hdim
  have hr : Module.finrank K (LinearMap.range f) ≤ 1 := by
    simpa using (LinearMap.range f).finrank_le
  omega

/-- Deleting any slot and killing its square evaluation gives a marked point minor. -/
theorem twenty_of_point (hp : MarkedRowPoint) {A : Labels} {B C : Code} {J : Slots}
    {u : Vec} (hu : u ≠ 0) {U : Submodule K Square} (hU : U ≤ rowCut u)
    (hB : lineOne B) (hm : Minor A B C J U ⊤) (hd : 6 ≤ Module.finrank K U) :
    20 ≤ J.card := by
  have hn := hp A B C J u hu U hU hB hm (by omega)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  let V := U ⊓ LinearMap.ker (aForm (A i))
  have hv : 5 ≤ Module.finrank K V := by
    dsimp [V]
    have := cut_one U (A i)
    omega
  have hminor : Minor A B C (J.erase i) V ⊤ := by
    intro X hX Y hY Z
    have hz : squarePair (A i) X = 0 := hX.2
    rw [Finset.sum_erase _ (by rw [hz, zero_mul, zero_mul])]
    exact hm X hX.1 Y hY Z
  have := hp A B C (J.erase i) u hu V (inf_le_left.trans hU) hB hminor hv
  have := Finset.card_erase_add_one hi
  omega

/-- A second codeword on the support of a binary word partitions that support
with its difference. At distance four the partition would use eight sites. -/
private theorem short_support {C : Code} (h4 : ∀ Y ≠ 0, 4 ≤ wt (C Y))
    {Z : Rect} (hn : Z ≠ 0) (hw : wt (C Z) ≤ 7) :
    dim (onSlots C (hits (C Z))) ≤ 1 := by
  let I := hits (C Z)
  have hle : onSlots C I ≤ K ∙ Z := by
    intro Y hY
    by_cases h0 : Y = 0
    · exact h0 ▸ Submodule.zero_mem _
    by_cases he : Z = Y
    · exact he ▸ Submodule.mem_span_singleton_self Z
    have hsub : hits (C Y) ⊆ I := by
      intro i hi
      by_contra hout
      exact (Finset.mem_filter.mp hi).2 (hY i hout)
    have hdiff : hits (C (Z - Y)) ⊆ I \ hits (C Y) := by
      intro i hi
      have hh : C Z i ≠ C Y i := sub_ne_zero.mp (by
        simpa only [map_sub, Pi.sub_apply] using (Finset.mem_filter.mp hi).2)
      have hin : i ∈ I := by
        by_contra hout
        have hz : C Z i = 0 := by simpa [I, hits] using hout
        exact hh (hz.trans (hY i hout).symm)
      have bin : ∀ a b : K, a ≠ 0 → b ≠ 0 → a = b := by decide
      exact Finset.mem_sdiff.mpr ⟨hin, fun h =>
        hh (bin _ _ (Finset.mem_filter.mp hin).2 (Finset.mem_filter.mp h).2)⟩
    have hlen := Finset.card_sdiff_add_card_eq_card hsub
    have hs := Finset.card_le_card hdiff
    have h₁ := h4 Y h0
    have h₂ := h4 (Z - Y) (sub_ne_zero.mpr he)
    change I.card ≤ 7 at hw
    unfold wt at h₁ h₂
    omega
  exact (Submodule.finrank_mono hle).trans_eq (finrank_span_singleton hn)

/-- The two alternatives use the actual active set. In the four-site case
the square kernel is the whole row cut. Both the row minor and the cubic
point minor attain their respective lower bounds. -/
theorem light_cases {A : Labels} {B C : Code} (ht : Identities A B C)
    (hB : lineOne B) (point : CubePoint) (rowPoint : MarkedRowPoint)
    {u : Vec} {v : Wide} (hn : lineMap u v ≠ 0) (hw : wt (C (lineMap u v)) ≤ 7) :
    let I := hits (C (lineMap u v))
    let U := aCut A I
    let V := onSlots B Iᶜ
    v ≠ 0 ∧ V ≤ colCut v ∧
    ((I.card = 4 ∧ U = rowCut u ∧ dim V = 8 ∧
      (∃ L D, Minor A B D L (rowCut u) ⊤ ∧ L.card = 20) ∧
      (∃ J D, Minor A B D J ⊤ V ∧ J.card = 21)) ∨
     (I.card = 7 ∧ Module.finrank K U = 4 ∧ dim V = 7 ∧
      ∃ J D, Minor A B D J ⊤ V ∧ J.card ≤ 18)) := by
  have hv : v ≠ 0 := fun e => hn (by rw [e, map_zero])
  have hu : u ≠ 0 := by rintro rfl; apply hn; ext i j; simp [lineMap]
  let I := hits (C (lineMap u v))
  let U := aCut A I
  let V := onSlots B Iᶜ
  obtain ⟨ha, hb, hs⟩ := pure_subrank ht hu hv
  change U ≤ rowCut u at ha
  change V ≤ colCut v at hb
  change 18 ≤ I.card + Module.finrank K U + dim V at hs
  change I.card ≤ 7 at hw
  have hmin : 4 ≤ I.card := wt_four ht hB hn
  have hshort : dim (onSlots C I) ≤ 1 :=
    short_support (fun _ h => wt_four ht hB h) hn hw
  have small (T : Submodule K Rect) : dim (onSlots C I ⊓ T) ≤ 1 :=
    (Submodule.finrank_mono inf_le_left).trans hshort
  have h6 : Module.finrank K U ≤ 6 := (Submodule.finrank_mono ha).trans_eq (dim_rowCut hu)
  have h8 : dim V ≤ 8 := by
    by_contra! hd
    have he := Submodule.eq_of_le_of_finrank_le hb
      (show dim (colCut v) ≤ dim V by rw [dim_colCut hv]; omega)
    have := hB v hv I he.ge
    omega
  obtain ⟨J, D, hm, hJ⟩ := substitute ht I ⊤ V (colSpace v) (.inr le_rfl)
    (fun X _ _ hy _ hz => tensor_colCut (hb hy) hz X)
  obtain ⟨L, E, hrow, hL⟩ := substitute ht I U ⊤ (pure u) (.inl le_rfl)
    (fun _ hx Y _ _ hz => tensor_rowCut (ha hx) hz Y)
  rw [dim_colSpace hv] at hJ
  rw [pure_dim hu] at hL
  have hJs := small (colSpace v)
  have hLs := small (pure u)
  have hj8 := cube_point point hv hb hm
  have hl6 := twenty_of_point rowPoint hu ha hB hrow
  have hl5 := rowPoint A B E L u hu U ha hB hrow
  refine ⟨hv, hb, ?_⟩
  by_cases hU : 6 ≤ Module.finrank K U
  · have he := Submodule.eq_of_le_of_finrank_le ha ((dim_rowCut hu).le.trans hU)
    have := hl6 hU
    have hv8 : 8 ≤ dim V := by omega
    have := hj8 hv8
    exact Or.inl ⟨show I.card = 4 by omega, he, show dim V = 8 by omega, ⟨L, E, he ▸ hrow, by omega⟩,
      ⟨J, D, hm, by omega⟩⟩
  · have hU4 : Module.finrank K U ≤ 4 := by
      by_contra! hd
      have := hl5 hd
      omega
    have hd7 : dim V ≤ 7 := by
      by_contra! hd
      have := hj8 hd
      omega
    exact Or.inr ⟨show I.card = 7 by omega, show Module.finrank K U = 4 by omega,
      show dim V = 7 by omega, J, D, hm, by omega⟩

private theorem six_away_from_four {A : Labels} {B C : Code} (ht : Identities A B C)
    (hB : lineOne B) (point : CubePoint) (rowPoint : MarkedRowPoint)
    (hfour : ∀ u v, wt (C (lineMap u v)) ≠ 4) : distance6 C := by
  intro Z hn
  by_cases hp : ∃ u, Z ∈ pure u
  · obtain ⟨u, v, rfl⟩ := hp
    by_contra! h
    rcases (light_cases ht hB point rowPoint hn (by omega)).2.2 with h4 | h7
    · exact hfour u v h4.1
    · have : wt (C (lineMap u v)) = 7 := h7.1
      omega
  · push Not at hp
    exact wt_ge_six_of_nonpure ht hp

private theorem profile_away_from_four {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) (planes : CubePlanes) (pair : PairBounds)
    (rowPoint : MarkedRowPoint) (hB4 : ∀ u v, wt (B (lineMap u v)) ≠ 4)
    (hC4 : ∀ u v, wt (C (lineMap u v)) ≠ 4) : Profile C := by
  have ht' := transpose_identities ht
  have hB := line_one_of_cube ht cube
  have hC := line_one_of_cube ht' cube
  have hB6 := six_away_from_four ht' hC point rowPoint hB4
  have hC6 := six_away_from_four ht hB point rowPoint hC4
  have hBP := plane_six ht hC6 pair
  refine ⟨?_, ?_, plane_six ht' hB6 pair⟩
  · intro u Z hz hn
    obtain ⟨v, rfl⟩ := hz
    by_contra! hlight
    obtain ⟨hv, hV, hc⟩ := light_cases ht hB point rowPoint hn (by omega)
    rcases hc with h4 | ⟨h7, _, hd, J, D, hm, hJ⟩
    · exact hC4 u v h4.1
    let I := hits (C (lineMap u v))
    let V := onSlots B Iᶜ
    change I.card = 7 at h7
    change dim V = 7 at hd
    obtain ⟨e⟩ := CubeChart.nonempty hv
    have he : 7 ≤ Module.finrank K (e.pullback V) := by rw [e.finrank_pullback hV, hd]
    have hm' := e.minor hm
    rcases planes _ _ _ _ _ he hm' hJ with ⟨w, hw, hW⟩ | ⟨t, htn, hW⟩
    · obtain ⟨w', hli, hsub⟩ := colBlock_plane e hw hW
      have := hBP w' v hli I hsub
      omega
    · have := inner_silents htn pair hW he hm' hJ
      have := silent_nine htn (ht' t) hB6
      omega
  · intro v hv I hI
    have hcut : colCut v ≤ onSlots C Iᶜ := by
      intro Y hy
      apply hI
      intro i
      rw [dotProduct_comm]
      exact ((mem_widthPlane v v Y).mp hy i).1
    exact (hC v hv I hcut).trans (by decide)

/-- Under the marked point bound, a 27-term formula must have a pure test of
weight four in at least one rectangular slot. -/
theorem four_of_identities {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) (planes : CubePlanes) (pair : PairBounds)
    (rowPoint : MarkedRowPoint) :
    (∃ u v, wt (B (lineMap u v)) = 4) ∨ (∃ u v, wt (C (lineMap u v)) = 4) := by
  by_contra! h
  exact exclude_profile ht
    (profile_away_from_four (transpose_identities ht) cube point planes pair rowPoint h.2 h.1)
    (profile_away_from_four ht cube point planes pair rowPoint h.1 h.2)

private theorem support_in {C : Code} {I : Slots} {Z : Rect} (h : Z ∈ onSlots C I) :
    hits (C Z) ⊆ I := by
  intro i hi
  by_contra hout
  exact (Finset.mem_filter.mp hi).2 (h i hout)

private theorem wt_partition (a b : Word) :
    wt a + wt (a - b) + (hits b).card = 2 * (hits a ∪ hits b).card := by
  have hd : hits (a - b) = (hits a ∪ hits b) \ (hits a ∩ hits b) := by
    ext i
    simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
      Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    exact (show ∀ x y : K, x - y ≠ 0 ↔ (x ≠ 0 ∨ y ≠ 0) ∧ ¬ (x ≠ 0 ∧ y ≠ 0) by decide) _ _
  have h1 := Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_left.trans Finset.subset_union_left : hits a ∩ hits b ⊆ hits a ∪ hits b)
  have h2 := Finset.card_union_add_card_inter (hits a) (hits b)
  unfold wt
  rw [hd]
  omega

private theorem dim_five_sites {C : Code} (h4 : ∀ Y ≠ 0, 4 ≤ wt (C Y))
    {I : Slots} (hi : I.card ≤ 5) : dim (onSlots C I) ≤ 1 := by
  by_cases he : onSlots C I = ⊥
  · rw [he, dim, finrank_bot]; decide
  obtain ⟨Z, hz, hn⟩ := (Submodule.ne_bot_iff _).mp he
  have hle : onSlots C I ≤ K ∙ Z := by
    intro Y hY
    by_cases h0 : Y = 0
    · exact h0 ▸ Submodule.zero_mem _
    by_cases hYZ : Z = Y
    · exact hYZ ▸ Submodule.mem_span_singleton_self Z
    have hs := Finset.card_le_card (Finset.union_subset (support_in hY) (support_in hz))
    have hw := wt_partition (C Y) (C Z)
    have h1 := h4 Y h0
    have h2 := h4 Z hn
    have h3 := h4 (Y - Z) (sub_ne_zero.mpr (Ne.symm hYZ))
    rw [map_sub] at h3
    change 4 ≤ (hits (C Z)).card at h2
    omega
  exact (Submodule.finrank_mono hle).trans_eq (finrank_span_singleton hn)

/-- Five labels in one pure row would leave at most nineteen products on
the full two-row input, including a possible output word on those five sites. -/
theorem row_four {A : Labels} {B C : Code} (ht : Identities A B C)
    (hB : lineOne B) (hp : MarkedRowPoint) {u : Vec} (hu : u ≠ 0)
    {S : Slots} (hS : rowCut u ≤ aCut A S) : S.card ≤ 4 := by
  by_contra! hs
  obtain ⟨I, hIS, hI⟩ := Finset.exists_subset_card_eq (show 5 ≤ S.card by omega)
  have hkill : rowCut u ≤ aCut A I := fun X hX i hi => hS hX i (hIS hi)
  obtain ⟨J, D, hm, hJ⟩ := substitute ht I (rowCut u) ⊤ (pure u) (.inl hkill)
    (fun _ hX Y _ _ hZ => tensor_rowCut hX hZ Y)
  have hd : dim (onSlots C I ⊓ pure u) ≤ 1 := (Submodule.finrank_mono inf_le_left).trans
    (dim_five_sites (fun _ h => wt_four ht hB h) hI.le)
  have := twenty_of_point hp hu le_rfl hB hm (dim_rowCut hu).ge
  rw [pure_dim hu] at hJ
  omega

/-- A weight-four support exhausts the labels in its pure square row. -/
theorem four_sites {A : Labels} {B C : Code} (ht : Identities A B C)
    (hB : lineOne B) (point : CubePoint) (hp : MarkedRowPoint) {u : Vec} {v : Wide}
    (hw : wt (C (lineMap u v)) = 4) :
    ∀ i, i ∈ hits (C (lineMap u v)) ↔ ∀ X ∈ rowCut u, squarePair (A i) X = 0 := by
  have hn : lineMap u v ≠ 0 := by rintro h; simp [h, wt, hits] at hw
  have hu : u ≠ 0 := by rintro rfl; apply hn; ext; simp [lineMap]
  let I := hits (C (lineMap u v))
  have hI : I.card = 4 := hw
  obtain ⟨_, _, h⟩ := light_cases ht hB point hp hn (by omega)
  rcases h with ⟨_, he, _⟩ | ⟨hs, _⟩
  · have hkill : rowCut u ≤ aCut A I := he.ge
    intro i
    refine ⟨fun hi X hx => hkill hx i hi, ?_⟩
    intro hzero
    by_contra hnot
    change i ∉ I at hnot
    have hs : rowCut u ≤ aCut A (insert i I) := by
      intro X hx k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hzero X hx
      · exact hkill hx k hk
    have hcard := row_four ht hB hp hu hs
    rw [Finset.card_insert_of_notMem hnot, hI] at hcard
    omega
  · change I.card = 7 at hs
    omega

/-- Off a pure four-word, every independent test in its four-dimensional row
uses at least five exterior sites. -/
theorem four_exterior_distance {A : Labels} {B C : Code} (ht : Identities A B C)
    (hB : lineOne B) (point : CubePoint) (hp : MarkedRowPoint) {u : Vec} {v : Wide}
    (hw : wt (C (lineMap u v)) = 4) {Y : Rect} (hY : Y ∈ pure u)
    (h0 : Y ≠ 0) (hne : Y ≠ lineMap u v) :
    5 ≤ (hits (C Y) \ hits (C (lineMap u v))).card := by
  let Z := lineMap u v
  let I := hits (C Z)
  have hI : I.card = 4 := hw
  have hs4 := four_sites ht hB point hp hw
  have far (W : Rect) (hW : W ∈ pure u) (hn : W ≠ 0) (hd : W ≠ Z) : 7 ≤ wt (C W) := by
    by_contra! hs
    obtain ⟨s, rfl⟩ := hW
    rcases (light_cases ht hB point hp hn (by omega)).2.2 with h | h
    · have hsub : hits (C (lineMap u s)) ⊆ I := by
        intro i hi
        exact (hs4 i).mpr ((four_sites ht hB point hp h.1 i).mp hi)
      have he : hits (C (lineMap u s)) = I := Finset.eq_of_subset_of_card_le hsub (hI.le.trans h.1.ge)
      have hcode : C (lineMap u s) = C Z := by
        funext i
        have hiff := Finset.ext_iff.mp he i
        simp only [I, hits, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
        exact (show ∀ a b : K, (a ≠ 0 ↔ b ≠ 0) → a = b by decide) _ _ hiff
      have hmin := wt_four ht hB (sub_ne_zero.mpr hd)
      simp [map_sub, hcode, wt, hits] at hmin
    · have h7 : wt (C (lineMap u s)) = 7 := h.1
      omega
  have hd : Y - Z ≠ Z := by
    intro e
    apply h0
    rw [sub_eq_iff_eq_add.mp e]
    funext j k
    exact CharTwo.add_self_eq_zero (Z j k)
  have h1 := far Y hY h0 hne
  have h2 := far (Y - Z) ((pure u).sub_mem hY ⟨v, rfl⟩) (sub_ne_zero.mpr hne) hd
  rw [map_sub] at h2
  have hcount := wt_partition (C Y) (C Z)
  have hsplit := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_union_right : I ⊆ hits (C Y) ∪ I)
  have he : (hits (C Y) ∪ I) \ I = hits (C Y) \ I := by ext i; by_cases hi : i ∈ I <;> simp [hi]
  rw [he] at hsplit
  change wt (C Y) + wt (C Y - C Z) + I.card = 2 * (hits (C Y) ∪ I).card at hcount
  change 5 ≤ (hits (C Y) \ I).card
  omega

/-- In the four-site case the other twenty-three square labels give distinct,
nonzero functionals on the two-row input. -/
theorem four_exterior_labels {A : Labels} {B C : Code} (ht : Identities A B C)
    (hB : lineOne B) (point : CubePoint) (hp : MarkedRowPoint) {u : Vec} {v : Wide}
    (hw : wt (C (lineMap u v)) = 4) :
    let I := hits (C (lineMap u v))
    let f := fun i (X : rowCut u) => squarePair (A i) X
    (∀ i ∉ I, f i ≠ 0) ∧ Set.InjOn f (↑Iᶜ : Set (Fin 27)) := by
  let Z := lineMap u v
  let I := hits (C Z)
  have hI : I.card = 4 := hw
  have hZ : Z ≠ 0 := by rintro h; change wt (C Z) = 4 at hw; simp [h, wt, hits] at hw
  have hu : u ≠ 0 := by rintro rfl; apply hZ; ext; simp [Z, lineMap]
  have hs := four_sites ht hB point hp hw
  refine ⟨fun i hi he => hi ((hs i).mpr (fun X hx => congrFun he ⟨X, hx⟩)), ?_⟩
  intro i hi j hj he
  by_contra hij
  have hiI : i ∉ I := Finset.mem_compl.mp hi
  have hjI : j ∉ I := Finset.mem_compl.mp hj
  let S := I ∪ {i, j}
  let V := rowCut u ⊓ LinearMap.ker (aForm (A i))
  have hS : S.card = 6 := by
    have hdis : Disjoint I {i, j} := by
      rw [Finset.disjoint_left]
      intro k hk h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact hiI hk
      · exact hjI (Finset.mem_singleton.mp h ▸ hk)
    rw [Finset.card_union_of_disjoint hdis, hI, Finset.card_pair hij]
  have hd : 5 ≤ Module.finrank K V := by
    have h := cut_one (rowCut u) (A i)
    rw [dim_rowCut hu] at h
    dsimp [V]
    omega
  have hkill : V ≤ aCut A S := by
    intro X hx k hk
    rcases Finset.mem_union.mp hk with h | h
    · exact (hs k).mp h X hx.1
    rcases Finset.mem_insert.mp h with rfl | h
    · exact hx.2
    · obtain rfl := Finset.mem_singleton.mp h
      exact (congrFun he ⟨X, hx.1⟩).symm.trans hx.2
  have hshort : onSlots C S ⊓ pure u ≤ K ∙ Z := by
    intro Y hY
    by_cases h0 : Y = 0
    · exact h0 ▸ Submodule.zero_mem _
    by_cases hd' : Z = Y
    · exact hd' ▸ Submodule.mem_span_singleton_self Z
    have hfar := four_exterior_distance ht hB point hp hw hY.2 h0 (Ne.symm hd')
    change 5 ≤ (hits (C Y) \ I).card at hfar
    have hsubset : hits (C Y) \ I ⊆ {i, j} := by
      intro k hk
      obtain ⟨hkY, hkI⟩ := Finset.mem_sdiff.mp hk
      exact (Finset.mem_union.mp (support_in hY.1 hkY)).resolve_left hkI
    have hc := Finset.card_le_card hsubset
    rw [Finset.card_pair hij] at hc
    exact (not_le.mpr (by decide : 2 < 5) (hfar.trans hc)).elim
  have hx := (Submodule.finrank_mono hshort).trans_eq (finrank_span_singleton hZ)
  obtain ⟨J, D, hm, hJ⟩ := substitute ht S V ⊤ (pure u) (.inl hkill)
    (fun _ hX Y _ _ hW => tensor_rowCut hX.1 hW Y)
  have := hp A B D J u hu V inf_le_left hB hm hd
  change dim (onSlots C S ⊓ pure u) ≤ 1 at hx
  rw [hS, pure_dim hu] at hJ
  omega

end MarkedFull
end Lower28
