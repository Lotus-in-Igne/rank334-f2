module
public import Lower28.Geo
public import Lower28.CubeCounts

@[expose] public section

open scoped BigOperators

namespace Lower28

/-- Square matrices of rank at most one, including the zero matrix. -/
def simpleSquare (x : Square) : Prop := ∃ u v : Vec, x = fun i j => u i * v j

/-- Two vectors with vanishing two-by-two minors share a nonzero direction,
even when both vectors vanish. -/
private theorem common_direction (u v : Vec) (h : ∀ i j, u i * v j = u j * v i) :
    ∃ t : Vec, t ≠ 0 ∧ ∃ a b : K, u = a • t ∧ v = b • t := by
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · exact ⟨Pi.single 0 1, by simp, 0, 0, by simp [hu], by simp [hv]⟩
    · exact ⟨v, hv, 0, 1, by simp [hu], by simp⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have hi1 : u i = 1 := (show ∀ c : K, c ≠ 0 → c = 1 by decide) _ hi
  refine ⟨u, hu, 1, v i, by simp, ?_⟩
  funext j
  simpa [hi1, mul_comm] using h i j

private theorem outer_on_rowCut {t : Vec} {Y : Square} (hY : Y ∈ rowCut t)
    (a : K) (v : Vec) : squarePair (fun i j => (a • t) i * v j) Y = 0 := by
  unfold squarePair
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  calc
    _ = (a * v j) * ∑ i, t i * Y i j := by
      simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_comm, mul_left_comm]
    _ = 0 := by rw [hY j, mul_zero]

private theorem outer_on_colBlock {w : Vec} {Y : Square} (hY : Y ∈ colBlock w)
    (u : Vec) (b : K) : squarePair (fun i j => u i * (b • w) j) Y = 0 := by
  unfold squarePair
  apply Finset.sum_eq_zero
  intro i _
  calc
    _ = (u i * b) * dotProduct (Y i) w := by
      simp only [dotProduct, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_comm, mul_left_comm]
    _ = 0 := by rw [hY i, mul_zero]

/-- Each two-by-two minor of the sum factors into minors of the left
and right vectors. Vanishing forces a common direction on one side. -/
theorem simple_aligned {x y : Square} (hx : simpleSquare x) (hy : simpleSquare y)
    (hz : simpleSquare (x + y)) : Aligned x y := by
  obtain ⟨u, v, rfl⟩ := hx
  obtain ⟨s, t, rfl⟩ := hy
  by_cases hrow : ∀ i j, u i * s j = u j * s i
  · obtain ⟨d, hd, a, b, rfl, rfl⟩ := common_direction u s hrow
    exact Or.inr ⟨d, hd, fun Y hY => ⟨outer_on_rowCut hY a v, outer_on_rowCut hY b t⟩⟩
  push Not at hrow
  obtain ⟨i, j, hij⟩ := hrow
  obtain ⟨p, q, hpq⟩ := hz
  have he (r k : Fin 3) : u r * v k + s r * t k = p r * q k :=
    congrFun (congrFun hpq r) k
  have hcol (k l : Fin 3) : v k * t l = v l * t k := by
    have hm : (u i * s j - u j * s i) * (v k * t l - v l * t k) = 0 := by
      calc
        _ = (u i * v k + s i * t k) * (u j * v l + s j * t l) -
            (u i * v l + s i * t l) * (u j * v k + s j * t k) := by ring
        _ = 0 := by simp only [he]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hij))
  obtain ⟨w, hw, a, b, rfl, rfl⟩ := common_direction v t hcol
  exact Or.inl ⟨w, hw, fun Y hY => ⟨outer_on_colBlock hY u a, outer_on_colBlock hY s b⟩⟩

/-- Any nonsimple member of the binary span can serve as its first
generator without changing which labels are counted. -/
theorem plane_count_of_nonsimple (h : ∀ x y, ¬ simpleSquare x → CubeCount x y 19) :
    CubePlanes := by
  apply planes_of_count
  intro x y
  by_cases hx : simpleSquare x
  · by_cases hy : simpleSquare y
    · by_cases hz : simpleSquare (x + y)
      · exact Or.inr (simple_aligned hx hy hz)
      · left
        have he : x + y + y = x := by
          funext i j
          exact CharTwo.add_cancel_right (x i j) (y i j)
        simpa only [CubeCount, he, and_comm, and_left_comm, and_assoc] using h (x + y) y hz
    · left
      simpa only [CubeCount, add_comm y x, and_comm, and_left_comm, and_assoc] using h y x hy
  · exact Or.inl (h x y hx)

end Lower28
