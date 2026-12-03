module
public import Lower28.Basic

@[expose] public section

namespace Lower28

/-- A nonzero direction gives a copy of the four-dimensional row space. -/
theorem pure_dim {v : Vec} (hv : v ≠ 0) : dim (pure v) = 4 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hinj : Function.Injective (lineMap v) := by
    intro a b hab
    funext j
    exact mul_left_cancel₀ hi (congrFun (congrFun hab i) j)
  rw [dim, pure, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]

end Lower28
