module
public import Lower28.PlaneProof
public import Lower28.RankOne
public import Lower28.Pair
public import Lower28.Padding
public import Lower28.CubeCuts
public import Lower28.InnerSilent

@[expose] public section

namespace Lower28

private theorem line_two_of_one {B : Code} (h : lineOne B) : widthLineCap2 B := by
  intro v hv I hI
  have hlo : colCut v ≤ onSlots B Iᶜ := by
    intro Y hy
    apply hI
    intro i
    rw [dotProduct_comm]
    exact ((mem_widthPlane v v Y).mp hy i).1
  exact (h v hv I hlo).trans (by decide)

private theorem profile_of_minors {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : CubeBounds) (rows : RowBounds) (pair : PairBounds) : Profile B :=
  ⟨pure_eight_of_minors (transpose_identities ht) cube rows,
    line_two_of_one (line_one ht cube),
    plane_six ht (six_of_pure ht (pure_eight_of_minors ht cube rows)) pair⟩

/-- Reduction of the 27-term exclusion to three smaller tensor bounds. -/
theorem exclude27_of_minors (cube : CubeBounds) (rows : RowBounds) (pair : PairBounds)
    (A : Labels) (b c : Fin 27 → Rect) : ¬ Computes A b c := by
  intro h
  have ht := contraction h
  exact exclude_profile ht (profile_of_minors ht cube rows pair)
    (profile_of_minors (transpose_identities ht) cube rows pair)

theorem lower28_of_minors (cube : CubeBounds) (rows : RowBounds) (pair : PairBounds)
    {n : ℕ} (h : HasAlgorithm n) : 28 ≤ n := by
  by_contra! hl
  obtain ⟨a, b, c, hc⟩ := hasAlgorithm_27_iff.mp (pad_to h (by omega))
  exact exclude27_of_minors cube rows pair a b c hc

private theorem pure_eight_of_tables {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) (planes : CubePlanes)
    (rows : RowBounds) (pair : PairBounds) : pureEight C := by
  intro u Z hZ hn
  obtain ⟨v, rfl⟩ := hZ
  by_contra! hw
  let I := hits (C (lineMap u v))
  let V := onSlots B Iᶜ
  obtain ⟨hv, hs, hd, hV, J, C', hm, hJ⟩ := rank_one_exception ht
    (line_one_of_cube ht cube) rows (fun _ _ _ hv _ hV hm => cube_point point hv hV hm) hn hw
  change I.card = 7 at hs
  change dim V = 7 at hd
  obtain ⟨e⟩ := CubeChart.nonempty hv
  have he : 7 ≤ Module.finrank K (e.pullback V) := by rw [e.finrank_pullback hV, hd]
  have hj := e.minor hm
  rcases planes _ _ _ J _ he hj hJ with ⟨w, hw', hwV⟩ | ⟨t, ht', htV⟩
  · obtain ⟨w', hli, hsub⟩ := colBlock_plane e hw' hwV
    have h6 := plane_six ht (six_of_points ht cube point rows) pair w' v hli I hsub
    omega
  · have h12 := inner_silents ht' pair htV he hj hJ
    have h9 := silent_nine ht' (transpose_identities ht t)
      (six_of_points (transpose_identities ht) cube point rows)
    omega

private theorem profile_of_tables {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) (planes : CubePlanes)
    (rows : RowBounds) (pair : PairBounds) : Profile B :=
  ⟨pure_eight_of_tables (transpose_identities ht) cube point planes rows pair,
    line_two_of_one (line_one_of_cube ht cube),
    plane_six ht (six_of_points ht cube point rows) pair⟩

/-- Here the three cubic facts use standard, unmarked square products. -/
theorem lower28_of_tables (cube : Cube23) (point : CubePoint) (planes : CubePlanes)
    (rows : RowBounds) (pair : PairBounds) {n : ℕ} (h : HasAlgorithm n) : 28 ≤ n := by
  by_contra! hl
  obtain ⟨a, b, c, hc⟩ := hasAlgorithm_27_iff.mp (pad_to h (by omega))
  have ht := contraction hc
  exact exclude_profile ht (profile_of_tables ht cube point planes rows pair)
    (profile_of_tables (transpose_identities ht) cube point planes rows pair)

end Lower28
