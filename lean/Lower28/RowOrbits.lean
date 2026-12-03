module
public import Lower28.RowChart
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

open scoped BigOperators Matrix

namespace Lower28

abbrev RowChange (n : ℕ) := (Matrix (Fin n) (Fin n) K)ˣ

def rowRankOneNormal : RowBox := Matrix.single 1 2 1

def rowRankTwoNormal : RowBox := !![1, 0, 0; 0, 1, 0]

@[simp] theorem rowPair_rankOneNormal (X : RowBox) :
    rowPair rowRankOneNormal X = X 1 2 := by
  change (∑ r, ∑ t, Matrix.single 1 2 (1 : K) r t * X r t) = _
  simp [Matrix.single_apply, ite_mul, ite_and]

@[simp] theorem rowPair_rankTwoNormal (X : RowBox) :
    rowPair rowRankTwoNormal X = X 0 0 + X 1 1 := by
  change (∑ r, ∑ t, rowRankTwoNormal r t * X r t) = _
  simp [rowRankTwoNormal, Fin.sum_univ_two, Fin.sum_univ_three]

private def rowChanges : Fin 3 → Matrix (Fin 2) (Fin 2) K :=
  ![1, !![0, 1; 1, 0], !![1, 1; 0, 1]]

private theorem rowChanges_sq : ∀ i, rowChanges i * rowChanges i = 1 := by
  decide +kernel

private def completeRankOne (v : Vec) (j k : Fin 3) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![Pi.single j 1, Pi.single k 1, v]

private def completeRankTwo (a : RowBox) (j : Fin 3) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![a 0, a 1, Pi.single j 1]

/-- Complete the two independent rows, or move the one independent row to the
bottom and complete it with two coordinate vectors. -/
private theorem normal_completion : ∀ a : RowBox, a ≠ 0 →
    (∃ j : Fin 3, (completeRankTwo a j).det ≠ 0) ∨
    ∃ i j k : Fin 3, (rowChanges i * Matrix.of a) 0 = 0 ∧
      (completeRankOne ((rowChanges i * Matrix.of a) 1) j k).det ≠ 0 := by
  simp only [Matrix.det_fin_three]
  decide +kernel

/-- Every nonzero binary normal is in the orbit of one of the two coordinate normals. -/
theorem row_normal_orbit {a : RowBox} (ha : a ≠ 0) :
    ∃ (L : RowChange 2) (P : RowChange 3),
      Matrix.of a = L.val * Matrix.of rowRankOneNormal * P.valᵀ ∨
      Matrix.of a = L.val * Matrix.of rowRankTwoNormal * P.valᵀ := by
  rcases normal_completion a ha with ⟨j, hj⟩ | ⟨i, j, k, hzero, hjk⟩
  · obtain ⟨P, hP⟩ := (Matrix.isUnit_transpose _).mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hj))
    refine ⟨1, P, Or.inr ?_⟩
    rw [Units.val_one, Matrix.one_mul, hP, Matrix.transpose_transpose]
    ext r t
    fin_cases r <;>
      simp [rowRankTwoNormal, completeRankTwo, Matrix.mul_apply, Fin.sum_univ_three]
  · let L : RowChange 2 := ⟨rowChanges i, rowChanges i, rowChanges_sq i, rowChanges_sq i⟩
    obtain ⟨P, hP⟩ := (Matrix.isUnit_transpose _).mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hjk))
    have hrows : Matrix.of rowRankOneNormal *
        completeRankOne ((rowChanges i * Matrix.of a) 1) j k = rowChanges i * Matrix.of a := by
      ext r t
      change (Matrix.single (1 : Fin 2) (2 : Fin 3) (1 : K) *
        completeRankOne ((rowChanges i * Matrix.of a) 1) j k) r t = _
      fin_cases r
      · simpa using (congrFun hzero t).symm
      · simp [completeRankOne]
    refine ⟨L, P, Or.inl ?_⟩
    rw [hP, Matrix.transpose_transpose, Matrix.mul_assoc, hrows, ← Matrix.mul_assoc]
    change Matrix.of a = (rowChanges i * rowChanges i) * Matrix.of a
    rw [rowChanges_sq, Matrix.one_mul]

/-- The two representatives lie in distinct orbits. -/
theorem row_normal_orbits_distinct (L : RowChange 2) (P : RowChange 3) :
    L.val * Matrix.of rowRankOneNormal * P.valᵀ ≠ Matrix.of rowRankTwoNormal := by
  have h₁ : (Matrix.of rowRankOneNormal).rank ≤ 1 := by
    change (Matrix.single 1 2 (1 : K) : Matrix (Fin 2) (Fin 3) K).rank ≤ 1
    rw [Matrix.single_eq_single_vecMulVec_single]
    exact Matrix.rank_vecMulVec_le _ _
  have h₂ : 2 ≤ (Matrix.of rowRankTwoNormal).rank := by
    have h := Matrix.rank_submatrix_le (Matrix.of rowRankTwoNormal) id (Fin.castSucc (n := 2))
    have he : (Matrix.of rowRankTwoNormal).submatrix id (Fin.castSucc (n := 2)) = 1 := by
      decide +kernel
    rwa [he, Matrix.rank_one, Fintype.card_fin] at h
  intro h
  have hr := (Matrix.rank_mul_le_left (L.val * Matrix.of rowRankOneNormal) P.valᵀ).trans
    ((Matrix.rank_mul_le_right L.val (Matrix.of rowRankOneNormal)).trans h₁)
  rw [h] at hr
  omega

/-- An inner coordinate change preserves each width cut and the marked bound. -/
theorem lineOne_inner {B : Code} (hb : lineOne B) (P : RowChange 3) :
    lineOne (B.comp (mulLeftLinearMap (Fin 4) K P.val)) := by
  intro v hv I hI
  apply hb v hv I
  intro Y hY i hi
  have hz : Matrix.of Y *ᵥ v = 0 :=
    funext fun t => ((mem_widthPlane v v Y).mp hY t).1
  let Y' : Rect := (P⁻¹).val * Matrix.of Y
  have hz' : Matrix.of Y' *ᵥ v = 0 := by
    change ((P⁻¹).val * Matrix.of Y) *ᵥ v = 0
    rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  have hY' : Y' ∈ colCut v :=
    (mem_widthPlane v v Y').mpr fun t => ⟨congrFun hz' t, congrFun hz' t⟩
  have undo : P.val * Matrix.of Y' = Matrix.of Y := by
    change P.val * ((P⁻¹).val * Matrix.of Y) = Matrix.of Y
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have h := hI hY' i hi
  change B (P.val * Matrix.of Y') i = 0 at h
  rwa [undo] at h

private theorem rowPair_change (L : Matrix (Fin 2) (Fin 2) K)
    (Q : Matrix (Fin 3) (Fin 3) K) (a X : RowBox) :
    rowPair a (Lᵀ * Matrix.of X * Q) = rowPair (L * Matrix.of a * Qᵀ) X := by
  have inner (U : RowBox) : rowPair a (Matrix.of U * Q) = rowPair (Matrix.of a * Qᵀ) U := by
    change (∑ r, dotProduct (a r) ((Matrix.of U * Q) r)) =
      ∑ r, dotProduct ((Matrix.of a * Qᵀ) r) (U r)
    refine Finset.sum_congr rfl fun r _ => ?_
    change dotProduct (a r) (U r ᵥ* Q) = dotProduct (a r ᵥ* Qᵀ) (U r)
    rw [← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
  refine (inner (Lᵀ * Matrix.of X)).trans ?_
  rw [Matrix.mul_assoc]
  change (∑ r, ∑ t, (Matrix.of a * Qᵀ) r t * (Lᵀ * Matrix.of X) r t) =
    ∑ r, ∑ t, (L * (Matrix.of a * Qᵀ)) r t * X r t
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  change dotProduct ((Matrix.of a * Qᵀ).col t) (Lᵀ *ᵥ (Matrix.of X).col t) =
    dotProduct (L *ᵥ (Matrix.of a * Qᵀ).col t) ((Matrix.of X).col t)
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem rowTensor_columns (X : RowBox) (Y : Rect) (Z : RowOutput) :
    rowTensor X Y Z =
      ∑ k, dotProduct (Matrix.of X *ᵥ (Matrix.of Y).col k) ((Matrix.of Z).col k) := by
  simp only [rowTensor, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.col_apply,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem rowTensor_change (L : RowChange 2) (P : RowChange 3)
    (X : RowBox) (Y : Rect) (Z : RowOutput) :
    rowTensor ((L⁻¹).valᵀ * Matrix.of X * (P⁻¹).val) (P.val * Matrix.of Y)
      (L.val * Matrix.of Z) = rowTensor X Y Z := by
  rw [rowTensor_columns, rowTensor_columns]
  refine Finset.sum_congr rfl fun k _ => ?_
  change dotProduct (((L⁻¹).valᵀ * Matrix.of X * (P⁻¹).val) *ᵥ
      (P.val *ᵥ (Matrix.of Y).col k)) (L.val *ᵥ (Matrix.of Z).col k) =
    dotProduct (Matrix.of X *ᵥ (Matrix.of Y).col k) ((Matrix.of Z).col k)
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc _ (P⁻¹).val, Units.inv_mul, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_transpose_mulVec,
    Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

/-- Pull back a product identity along the changes taking the normal to its
representative, with the same slots and width coordinates. -/
theorem rowMinor_change (L : RowChange 2) (P : RowChange 3)
    {a c : RowBox} {A : RowLabels} {B : Code} {C : RowOutput →ₗ[K] Word} {J : Slots}
    (ha : Matrix.of a = L.val * Matrix.of c * P.valᵀ)
    (hm : RowMinor A B C J (rowHyperplane a)) :
    RowMinor (fun s => (L⁻¹).val * Matrix.of (A s) * (P⁻¹).valᵀ)
      (B.comp (mulLeftLinearMap (Fin 4) K P.val))
      (C.comp (mulLeftLinearMap (Fin 4) K L.val)) J (rowHyperplane c) := by
  have hc : (L⁻¹).val * Matrix.of a * (P⁻¹).valᵀ = Matrix.of c := by
    rw [ha, Matrix.mul_assoc L.val, ← Matrix.mul_assoc (L⁻¹).val, Units.inv_mul,
      Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, Units.inv_mul,
      Matrix.transpose_one, Matrix.mul_one]
  intro X hX Y Z
  let X' : RowBox := (L⁻¹).valᵀ * Matrix.of X * (P⁻¹).val
  have hX' : X' ∈ rowHyperplane a := by
    change rowPair a ((L⁻¹).valᵀ * Matrix.of X * (P⁻¹).val) = 0
    rw [rowPair_change, hc]
    exact hX
  simpa only [X', rowPair_change, rowTensor_change, LinearMap.comp_apply,
    mulLeftLinearMap_apply] using hm X' hX' (P.val * Matrix.of Y) (L.val * Matrix.of Z)

/-- The marked bound on the hyperplane with a fixed coordinate normal. -/
def RowPointAt (a : RowBox) : Prop :=
  ∀ (A : RowLabels) (B : Code) (C : RowOutput →ₗ[K] Word) (J : Slots),
    lineOne B → RowMinor A B C J (rowHyperplane a) → 19 ≤ J.card

theorem row_point_of_canonical
    (h₁ : RowPointAt rowRankOneNormal) (h₂ : RowPointAt rowRankTwoNormal) : RowPoint := by
  intro A B C J a ha hb hm
  obtain ⟨L, P, h⟩ := row_normal_orbit ha
  have bound {c : RowBox} (hc : RowPointAt c) (e : Matrix.of a = L.val * Matrix.of c * P.valᵀ) :
      19 ≤ J.card :=
    hc _ _ _ J (lineOne_inner hb P) (rowMinor_change L P e hm)
  exact h.elim (bound h₁) (bound h₂)

theorem row_point_iff_canonical :
    RowPoint ↔ RowPointAt rowRankOneNormal ∧ RowPointAt rowRankTwoNormal := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ => row_point_of_canonical h₁ h₂⟩
  · intro A B C J
    exact h A B C J _ (by decide +kernel)
  · intro A B C J
    exact h A B C J _ (by decide +kernel)

end Lower28
