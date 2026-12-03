module
public import Lower28.Thin

@[expose] public section

open scoped BigOperators

namespace Lower28

private def pairing {n : ℕ} (a X : Fin 3 → Fin n → K) : K := ∑ j, ∑ k, a j k * X j k

private theorem expand_pairing {n : ℕ} (J : Slots) (d : Word)
    (a : Fin 27 → Fin 3 → Fin n → K) (X : Fin 3 → Fin n → K) :
    (∑ s ∈ J, d s * pairing (a s) X) = ∑ j, ∑ k, (∑ s ∈ J, d s * a s j k) * X j k := by
  simp only [pairing, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

private theorem thin_tensor {A : Labels} {B C : ThinLabels} {J : Slots}
    (h : ThinFormula A B C J) (X : Square) (Y Z : Thin) :
    (∑ s ∈ J, squarePair (A s) X * pairing (B s) Y * pairing (C s) Z) =
      ∑ i, ∑ j, X i j * dotProduct (Y j) (Z i) := by
  have hz (i j l : Fin 3) (r : Fin 2) :
      (∑ s ∈ J, A s i j * B s l r * pairing (C s) Z) = if j = l then Z i r else 0 := by
    rw [expand_pairing]
    simp_rw [h i j l]
    by_cases he : j = l <;> simp [he, ite_and, ite_mul]
  have hy (i j : Fin 3) :
      (∑ s ∈ J, pairing (B s) Y * pairing (C s) Z * A s i j) = dotProduct (Y j) (Z i) := by
    calc
      _ = ∑ s ∈ J, A s i j * pairing (C s) Z * pairing (B s) Y := by
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by
        rw [expand_pairing]
        simp_rw [mul_right_comm (A _ i j) (pairing (C _) Z), hz]
        simp [dotProduct, mul_comm]
  calc
    _ = ∑ s ∈ J, pairing (B s) Y * pairing (C s) Z * pairing (A s) X := by
      apply Finset.sum_congr rfl
      intro s _
      change pairing (A s) X * _ * _ = _
      ring
    _ = _ := by
      rw [expand_pairing]
      simp_rw [hy, mul_comm (dotProduct _ _)]

private def firstWidths (Y : Rect) : Thin := fun j r => Y j r.castSucc.castSucc

private def thinCode (b : ThinLabels) : Code where
  toFun Y s := pairing (b s) (firstWidths Y)
  map_add' X Y := by ext; simp [pairing, firstWidths, mul_add, Finset.sum_add_distrib]
  map_smul' a X := by ext; simp [pairing, firstWidths, mul_left_comm, Finset.mul_sum, mul_add]

/-- Interpret a coefficient formula on the first two standard widths. -/
theorem thin_lower (hp : CubePoint) {A : Labels} {B C : ThinLabels} {J : Slots}
    (h : ThinFormula A B C J) : 15 ≤ J.card := by
  let v : Wide := Pi.single 2 1
  let w : Wide := Pi.single 3 1
  have hvw : LinearIndependent K ![v, w] := by
    apply linearIndependent_fin2.mpr
    constructor
    · intro he
      simpa [w] using congrFun he 3
    · intro a he
      simpa [v, w] using congrFun he 2
  apply pair_lower_of_point hp hvw (A := A) (B := thinCode B) (C := thinCode C)
  intro X _ Y hY Z
  have hy (j : Fin 3) : Y j 2 = 0 ∧ Y j 3 = 0 := by
    simpa [v, w] using (mem_widthPlane v w Y).mp hY j
  refine (thin_tensor h X (firstWidths Y) (firstWidths Z)).trans ?_
  unfold tensor
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [dotProduct, firstWidths, Fin.sum_univ_two, Fin.sum_univ_four, (hy j).1, (hy j).2,
    mul_add, mul_assoc]

theorem thin_nonzero (hp : CubePoint) {A : Labels} {B C : ThinLabels} {J : Slots}
    (h : ThinFormula A B C J) (hn : J.card = 15) (i : Fin 27) (hi : i ∈ J) :
    A i ≠ 0 ∧ B i ≠ 0 ∧ C i ≠ 0 := by
  suffices ¬ (A i = 0 ∨ B i = 0 ∨ C i = 0) by simpa only [not_or] using this
  intro hz
  have he : ThinFormula A B C (J.erase i) := by
    intro j k l m r s
    rw [← h j k l m r s]
    apply Finset.sum_erase
    rcases hz with hz | hz | hz <;> simp [hz]
  have := thin_lower hp he
  rw [Finset.card_erase_of_mem hi, hn] at this
  omega

private def cell {n : ℕ} (i : Fin 3) (j : Fin n) : Fin 3 → Fin n → K :=
  fun r k => if k = j then if r = i then 1 else 0 else 0

private theorem pair_cell (a : Square) (i j : Fin 3) : squarePair a (cell i j) = a i j := by
  simp [cell, squarePair, mul_ite]

/-- The input lift fills the width plane. A section of the output
projection preserves the pairing between the two sets of rows. -/
private theorem thin_chart {v w : Wide} (hvw : LinearIndependent K ![v, w]) :
    ∃ (E : Thin →ₗ[K] widthPlane v w) (D : Thin →ₗ[K] Rect), Function.Surjective E ∧
      ∀ Y Z r s, dotProduct ((E Y).val r) (D Z s) = dotProduct (Y r) (Z s) := by
  obtain ⟨G, F, hG, hF, hpair⟩ := widthPlane_restriction hvw
  obtain ⟨D, hD⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hF)
  let E := LinearMap.codRestrict (widthPlane v w) G hG
  have he (Y Z : Thin) (r s : Fin 3) :
      dotProduct ((E Y).val r) (D Z s) = dotProduct (Y r) (Z s) := by
    change dotProduct (G Y r) (D Z s) = _
    rw [hpair, show F (D Z) = Z from DFunLike.congr_fun hD Z]
  have hinj : Function.Injective E := by
    intro X Y h
    funext r
    apply dotProduct_eq
    intro z
    exact (he X (fun _ => z) r 0).symm.trans (by rw [h, he])
  have hd : Module.finrank K Thin = Module.finrank K (widthPlane v w) := by
    change Module.finrank K Thin = dim (widthPlane v w)
    rw [dim_widthPlane hvw, Module.finrank_pi_fintype]
    simp
  exact ⟨E, D, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj, he⟩

private theorem eq_on_cells {V : Submodule K Rect} {E : Thin →ₗ[K] V}
    (hE : Function.Surjective E) (b d : V →ₗ[K] K)
    (he : ∀ l r, b (E (cell l r)) = d (E (cell l r))) : b = d := by
  apply LinearMap.ext
  intro Y
  obtain ⟨X, rfl⟩ := hE Y
  have hx : X = ∑ l, ∑ r, X l r • cell l r := by
    ext i j
    simp [cell, Finset.sum_apply, mul_ite, -Fin.sum_univ_two]
  rw [hx]
  simp only [map_sum, map_smul, he]

/-- Pull a minor and a decomposable combination back to matrix units,
then transport the matching linear functional onto the full width plane. -/
theorem pair_of_thin (hp : CubePoint) (hs : ThinRigid) : PairBounds := by
  intro A B C J v w hvw V hV hm
  subst V
  refine ⟨pair_lower_of_point hp hvw hm, ?_⟩
  intro hn a b c he
  by_cases ha : a = 0
  · exact Or.inl ha
  by_cases hb : b = 0
  · exact Or.inr (Or.inl hb)
  obtain ⟨E, D, hE, hpair⟩ := thin_chart hvw
  let B' : ThinLabels := fun i l r => B (E (cell l r)) i
  let C' : ThinLabels := fun i m s => C (D (cell m s)) i
  let b' : Thin := fun l r => b (E (cell l r))
  have hform : ThinFormula A B' C' J := by
    intro j k l m r s
    have h := hm (cell j k) (by simp) _ (E (cell l r)).property (D (cell m s))
    simp only [pair_cell] at h
    refine h.trans ?_
    simp only [tensor, mul_assoc, ← Finset.mul_sum]
    change (∑ i, ∑ t, cell j k i t *
      dotProduct ((E (cell l r)).val t) (D (cell m s) i)) = _
    simp_rw [hpair]
    simp [cell, dotProduct, mul_ite, ite_and, eq_comm]
    simp only [← ite_and, and_comm, and_left_comm]
  have hb' : b' ≠ 0 := by
    intro hz
    apply hb
    exact eq_on_cells hE b 0 fun l r => congrFun (congrFun hz l) r
  let Q := J.filter fun i => c i ≠ 0
  have hsum : DyadSum A B' Q a b' := by
    intro j k l r
    have h := he (cell j k) (E (cell l r))
    simp only [pair_cell] at h
    refine h.trans ?_
    unfold Q
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases eq_zero_or_one_of_sq_eq_self (ZMod.pow_card (c i)) with hi | hi <;> simp [hi, B']
  obtain ⟨i, hi, hai, hbi⟩ := hs A B' C' J hform hn Q (Finset.filter_subset _ _) a b' ha hb' hsum
  let d := ((LinearMap.proj i).comp B).domRestrict (widthPlane v w)
  have hbd : b = d := eq_on_cells hE b d fun l r => congrFun (congrFun hbi l) r
  exact Or.inr (Or.inr ⟨i, hi, hai, fun Y => DFunLike.congr_fun hbd Y⟩)

end Lower28
