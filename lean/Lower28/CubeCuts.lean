module
public import Lower28.Geo
public import Lower28.RankOne

@[expose] public section

namespace Lower28

theorem line_one_of_cube {A : Labels} {B C : Code} (ht : Identities A B C)
    (hc : Cube23) : lineOne B :=
  line_one_of_full ht (fun _ _ _ hv hm => cube_full hc hv le_rfl hm (dim_colCut hv).ge)

theorem cube_point {A : Labels} {B C : Code} (hc : CubePoint)
    {J : Slots} {v : Wide} (hv : v ≠ 0) {V : Submodule K Rect}
    (hV : V ≤ colCut v) (hm : Minor A B C J ⊤ V) (hd : 8 ≤ dim V) : 21 ≤ J.card := by
  obtain ⟨W, B', C', hW, he⟩ := cube_restriction hv hV hm
  exact hc A B' C' J W (hW.symm ▸ hd) he

theorem six_of_points {A : Labels} {B C : Code} (ht : Identities A B C)
    (hc : Cube23) (hp : CubePoint) (hr : RowBounds) : distance6 C := by
  intro Z hn
  by_contra! hw
  by_cases he : ∃ u, Z ∈ pure u
  · obtain ⟨u, v, rfl⟩ := he
    obtain ⟨_, hs, _⟩ := rank_one_exception ht (line_one_of_cube ht hc) hr
      (fun _ _ _ hv _ hV hm => cube_point hp hv hV hm) hn (by omega)
    change wt (C (lineMap u v)) = 7 at hs
    omega
  · push Not at he
    exact (not_le_of_gt hw) (wt_ge_six_of_nonpure ht he)

/-- Transporting a two-column subspace back to the ambient width plane
requires the dual chart, including in isotropic directions. -/
theorem colBlock_plane {v : Wide} (e : CubeChart v) {V : Submodule K Rect}
    {w : Vec} (hw : w ≠ 0) (hs : colBlock w ≤ e.pullback V) :
    ∃ w' : Wide, LinearIndependent K ![w', v] ∧ widthPlane w' v ≤ V := by
  let Z : Square := fun _ => w
  let w' := e.output Z 0
  have hd (Y : Square) (r : Fin 3) : dotProduct (e.input Y r) w' = dotProduct (Y r) w :=
    e.pair_rows Y Z r 0
  refine ⟨w', linearIndependent_fin2.mpr ⟨e.ne_zero, ?_⟩, ?_⟩
  · intro a he
    apply hw
    apply dotProduct_eq_zero
    intro y
    let Y : Square := fun _ => y
    have hy : e.input Y ∈ colCut v := by rw [← e.range_input]; exact ⟨Y, rfl⟩
    have hh := ((mem_widthPlane v v _).mp hy 0).1
    change a • v = w' at he
    rw [dotProduct_comm]
    change dotProduct (Y 0) w = 0
    rw [← hd, ← he, dotProduct_smul, hh, smul_zero]
  · intro Y hY
    have h : Y ∈ LinearMap.range e.input := by
      rw [e.range_input]
      apply (mem_widthPlane v v Y).mpr
      intro r
      have hh := ((mem_widthPlane w' v _).mp hY r).2
      exact ⟨hh, hh⟩
    obtain ⟨X, rfl⟩ := h
    apply hs
    intro r
    rw [← hd]
    exact ((mem_widthPlane w' v _).mp hY r).1

end Lower28
