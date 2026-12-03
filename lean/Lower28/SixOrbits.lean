module
public import Lower28.SixSpaces
public import Lower28.RowChart

@[expose] public section
open scoped Matrix
namespace Lower28.SixSpaces

abbrev Change (n : ℕ) := (Matrix (Fin n) (Fin n) K)ˣ

/-- Change the inner and the width coordinates of the right input. -/
def inputChange (P : Change 3) (R : Change 4) : Rect →ₗ[K] Rect where
  toFun Y := (P.val * Matrix.of Y) * R.val
  map_add' y z := by
    change (P.val * (Matrix.of y + Matrix.of z)) * R.val = _
    rw [Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' a y := by
    change (P.val * (a • Matrix.of y)) * R.val = a • ((P.val * Matrix.of y) * R.val)
    rw [Matrix.mul_smul, Matrix.smul_mul]

theorem input_matrix (P : Change 3) (R : Change 4) (y : Rect) :
    Matrix.of (inputChange P R y) = (P.val * Matrix.of y) * R.val := rfl

theorem lineOne_change {B : Code} (hb : lineOne B) (P : Change 3) (R : Change 4) :
    lineOne (B.comp (inputChange P R)) := by
  intro v hv I hI
  let w : Wide := (↑R⁻¹ : Matrix _ _ K) *ᵥ v
  have hw : w ≠ 0 := by
    intro he
    have e := congrArg (R.val *ᵥ ·) he
    exact hv (by simpa [w, Matrix.mulVec_mulVec] using e)
  apply hb w hw I
  intro y hy i hi
  have hmem : inputChange P⁻¹ R⁻¹ y ∈ colCut v := by
    have hz : Matrix.of y *ᵥ w = 0 := funext fun j => ((mem_widthPlane w w y).mp hy j).1
    have hzero : (Matrix.of (inputChange P⁻¹ R⁻¹ y)) *ᵥ v = 0 := by
      rw [input_matrix, ← Matrix.mulVec_mulVec v, ← Matrix.mulVec_mulVec]
      change _ *ᵥ (Matrix.of y *ᵥ w) = 0
      rw [hz, Matrix.mulVec_zero]
    exact (mem_widthPlane v v _).mpr fun j => ⟨congrFun hzero j, congrFun hzero j⟩
  have he := hI hmem i hi
  have undo : inputChange P R (inputChange P⁻¹ R⁻¹ y) = y := by
    change Matrix.of (inputChange P R (inputChange P⁻¹ R⁻¹ y)) = Matrix.of y
    rw [input_matrix, input_matrix, ← Matrix.mul_assoc P.val, ← Matrix.mul_assoc P.val]
    simp [Matrix.mul_assoc]
  simpa only [LinearMap.comp_apply, undo] using he

/-- Membership in one of the six classes up to changes of input coordinates. -/
def InOrbit (A : RowLabels) (B : Code) (J : Slots) : Prop :=
  ∃ (c : Fin 6) (e : Left ≃ₗ[K] Left) (P : Change 3) (R : Change 4),
    Submodule.span K (Set.range fun i : J =>
      dyad (fun s X => rowPair (A s) (e X)) (B.comp (inputChange P R)) i) = space c

/-- The marked width obstruction survives every physical change of coordinates. -/
theorem exclude_orbits {A : RowLabels} {B : Code} {J : Slots} (hb : lineOne B) :
    ¬ InOrbit A B J := by
  rintro ⟨c, e, P, R, he⟩
  exact exclude c _ _ J (lineOne_change hb P R) he

/-- Covering the short unmarked products by their six AB orbits suffices
for the marked full-box lower bound. -/
theorem full_of_cover
    (h : ∀ (A : RowLabels) (B : Code) (C : RowOutput →ₗ[K] Word) (J : Slots),
      RowMinor A B C J ⊤ → J.card ≤ 20 → InOrbit A B J) : RowFull := by
  intro A B C J hb hm
  by_contra! hn
  exact exclude_orbits hb (h A B C J hm (by omega))

end Lower28.SixSpaces
