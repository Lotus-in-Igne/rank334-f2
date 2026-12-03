module
public import CubeBounds
public import CapCounts
public import Lower28.TwoColumns
public import Lower28.PencilLower

public section
namespace Lower28

/-- Every optimal two-column formula has a product span with exactly fifteen nonzero dyads. -/
theorem archived_pair : PairBounds := pair_of_caps archived_point (caps_of_rr HC.rr_all)

/-- A reduction using both marked two-row bounds over the binary field. -/
theorem lower28_of_rows (hr : RowBounds) {n : ℕ} (h : HasAlgorithm n) : 28 ≤ n :=
  lower28_of_rectangles hr archived_pair h

theorem exclude27_of_rows (hr : RowBounds) : ¬ HasAlgorithm 27 := by
  intro h
  have := lower28_of_rows hr h
  omega

theorem exclude27_of_full (h : RowFull) : ¬ HasAlgorithm 27 :=
  exclude27_of_rows (rows_of_full h)

theorem forced_four {A : Labels} {B C : Code} (ht : Identities A B C) :
    (∃ u v, wt (B (lineMap u v)) = 4) ∨ (∃ u v, wt (C (lineMap u v)) = 4) :=
  MarkedFull.four_of_identities ht archived_cube archived_point archived_planes
    archived_pair marked_point_proved

theorem nonempty_four_of_algorithm (h : HasAlgorithm 27) : Nonempty FourCase := by
  obtain ⟨_, _, _, hc⟩ := hasAlgorithm_27_iff.mp h
  exact four_case_of_identities (contraction hc) archived_cube archived_point
    archived_planes archived_pair

theorem lower28_of_no_four (hf : FourCase → False) {n : ℕ} (h : HasAlgorithm n) : 28 ≤ n := by
  by_contra! hn
  obtain ⟨F⟩ := nonempty_four_of_algorithm (pad_to h (by omega))
  exact hf F

/-- Binary 3×3 by 3×4 matrix multiplication has bilinear rank at least 28. -/
theorem rank_ge_28 {n : ℕ} (h : HasAlgorithm n) : 28 ≤ n :=
  lower28_of_no_four (Pencil.exclude_four
    (Pencil.facts_of_tables archived_cube archived_point archived_planes archived_pair)) h

/-- No choice of 27 triples of linear factors computes the product. -/
theorem exclude27 : ¬ HasAlgorithm 27 :=
  fun h => (by decide : ¬ 28 ≤ 27) (rank_ge_28 h)

private theorem expansion {m n : ℕ} (f : Matrix (Fin m) (Fin n) K →ₗ[K] K)
    (X : Matrix (Fin m) (Fin n) K) :
    (∑ j, ∑ k, f (Matrix.single j k 1) * X j k) = f X := by
  have he : (∑ j, ∑ k, X j k • Matrix.single j k (1 : K)) = X := by
    simpa [Matrix.smul_single] using Matrix.sum_sum_single X
  conv_rhs => rw [← he]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- The same bound using ordinary matrix multiplication and arbitrary
linear forms over the two-element field. -/
theorem bilinear_rank_ge_28 {n : ℕ}
    (a : Fin n → Matrix (Fin 3) (Fin 3) K →ₗ[K] K)
    (b : Fin n → Matrix (Fin 3) (Fin 4) K →ₗ[K] K)
    (c : Fin n → Matrix (Fin 3) (Fin 4) K)
    (h : ∀ X Y, ∑ i, (a i X * b i Y) • c i = X * Y) : 28 ≤ n := by
  apply rank_ge_28
  refine ⟨fun i j k => a i (Matrix.single j k 1), fun i j k => b i (Matrix.single j k 1),
    fun i j k => c i j k, ?_⟩
  intro X Y j k
  have he := congrArg (fun M => M j k) (h (Matrix.of X) (Matrix.of Y))
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at he
  have ha (i : Fin n) : squarePair (fun r t => a i (Matrix.single r t 1)) X =
      a i (Matrix.of X) := expansion _ _
  have hb (i : Fin n) : rectPair (fun t l => b i (Matrix.single t l 1)) Y =
      b i (Matrix.of Y) := expansion _ _
  simp only [ha, hb]
  exact he

end Lower28
