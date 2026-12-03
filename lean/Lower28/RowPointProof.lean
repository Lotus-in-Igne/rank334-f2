module
public import Lower28.MarkedCorner
public import Lower28.RowSecond
public import Lower28.MarkedFull

@[expose] public section
namespace Lower28

theorem row_rank_two : RowPointAt rowRankTwoNormal := by
  apply row_second_of_spans
  intro ι _ a c h
  let e := (Fintype.equivFin ι).symm
  refine MarkedRankTwo.rank_ge_nineteen (a ∘ e) (c ∘ e) ?_
  intro y w
  have he : Set.range (fun i => MarkedRankTwo.product ((a ∘ e) i) ((c ∘ e) i)) =
      Set.range (fun i => MarkedRankTwo.product (a i) (c i)) := by
    exact e.surjective.range_comp (fun i => MarkedRankTwo.product (a i) (c i))
  rw [he]
  exact h y w

/-- All binary hyperplanes of the two-row left input under the width condition. -/
theorem row_point_proved : RowPoint :=
  row_point_of_canonical MarkedCorner.rowPointAt_rankOneNormal row_rank_two

/-- Transfer the marked point theorem to the original three-row coordinates.
A six-dimensional restriction contains every point hyperplane. -/
theorem marked_point_proved : MarkedRowPoint := by
  intro A B C J u hu U hU hb hm hd
  obtain ⟨e⟩ := RowChart.nonempty hu
  have he := e.finrank_pullback hU
  have hr := e.minor hm
  by_cases h6 : 6 ≤ Module.finrank K (e.pullback U)
  · have htop : e.pullback U = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (e.pullback U).finrank_le
        (by rwa [finrank_rowBox]))
    rw [htop] at hr
    exact MarkedCorner.rowPointAt_rankOneNormal _ _ _ J hb
      (fun X _ => hr X Submodule.mem_top)
  · obtain ⟨a, ha, h⟩ := eq_rowHyperplane_of_finrank (W := e.pullback U) (by omega)
    exact row_point_proved _ _ _ J a ha hb (h ▸ hr)

theorem rows_of_full (h : RowFull) : RowBounds :=
  row_bounds_of_box h row_point_proved

end Lower28
