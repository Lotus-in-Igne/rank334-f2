module
public import Lower28.Substitute
public import Lower28.Capacity

@[expose] public section

open scoped BigOperators
namespace Lower28

private theorem seven_slots {C : Code} (hc : distance6 C) {I : Slots} (hI : I.card = 7) :
    dim (onSlots C I) ≤ 1 := by
  classical
  let U := onSlots C I
  letI : Fintype U := Fintype.ofFinite U
  let S := (Finset.univ : Finset U).erase 0
  have hmin : ∀ Z ∈ S, 6 ≤ wt (C (Z : Rect)) :=
    fun Z hZ => hc Z (by simpa [S] using hZ)
  have hlo := Finset.sum_le_sum hmin
  have hsum : (∑ Z ∈ S, wt (C (Z : Rect))) = ∑ Z : U, wt (C (Z : Rect)) :=
    Finset.sum_erase _ (by simp [wt, hits])
  rw [hsum, show (∑ _ ∈ S, 6) = (Fintype.card U - 1) * 6 by simp [S]] at hlo
  obtain ⟨a, ha, htotal⟩ := weight_total C U I le_rfl
  rw [hI] at ha
  have hhi := Nat.mul_le_mul_right (Fintype.card U) ha
  have hcard := CapacityProof.card_subcode U
  change dim U ≤ 1
  by_contra! hd
  have hmany : 4 ≤ 2 ^ dim U := CapacityProof.two_pow_mono (show 2 ≤ dim U by omega)
  omega

/-- A relation would eliminate one surviving product by changing only the output code. -/
private theorem pair_independent (h : PairBounds) {v w : Wide}
    (hvw : LinearIndependent K ![v, w]) {A : Labels} {B C : Code} {J : Slots}
    (hm : Minor A B C J ⊤ (widthPlane v w)) (hJ : J.card = 15) (c : Word)
    (hrel : ∀ (X : Square) (Y : Rect), Y ∈ widthPlane v w →
      ∑ i ∈ J, squarePair (A i) X * B Y i * c i = 0) :
    ∀ k ∈ J, c k = 0 := by
  intro k hk
  by_contra hn
  have hone : c k = 1 := (show ∀ a : K, a ≠ 0 → a = 1 by decide) _ hn
  let D := C - ((LinearMap.proj k).comp C).smulRight c
  have hminor : Minor A B D (J.erase k) ⊤ (widthPlane v w) := by
    intro X hX Y hY Z
    have hz : D Z k = 0 := by simp [D, hone]
    calc
      _ = ∑ i ∈ J, squarePair (A i) X * B Y i * D Z i :=
        Finset.sum_erase _ (by rw [hz, mul_zero])
      _ = (∑ i ∈ J, squarePair (A i) X * B Y i * C Z i) -
          (∑ i ∈ J, squarePair (A i) X * B Y i * c i) * C Z k := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        change squarePair (A i) X * B Y i * (C Z i - C Z k * c i) = _
        ring
      _ = tensor X Y Z := by rw [hrel X Y hY, zero_mul, sub_zero, hm X hX Y hY Z]
  have hlow := (h A B D _ v w hvw _ rfl hminor).1
  rw [Finset.card_erase_of_mem hk, hJ] at hlow
  omega

/-- Subtracting a matching survivor leaves a single product which vanishes
on the restricted inputs. Zero products need no correction. -/
private theorem split_product (h : PairBounds) {v w : Wide}
    (hvw : LinearIndependent K ![v, w]) {A : Labels} {B C : Code} {J : Slots}
    (hm : Minor A B C J ⊤ (widthPlane v w)) (hJ : J.card = 15) (i : Fin 27)
    (hspan : ∃ c : Word, ∀ X ∈ (⊤ : Submodule K Square), ∀ Y ∈ widthPlane v w,
      squarePair (A i) X * B Y i = ∑ j ∈ J, c j * squarePair (A j) X * B Y j) :
    ∃ (d : Rect →ₗ[K] K) (e : Word),
      (∀ (X : Square) (Y : Rect), Y ∈ widthPlane v w → squarePair (A i) X * d Y = 0) ∧
      (∀ (X : Square) (Y : Rect), squarePair (A i) X * B Y i =
        squarePair (A i) X * d Y + ∑ j ∈ J, squarePair (A j) X * B Y j * e j) := by
  let b (k : Fin 27) : Rect →ₗ[K] K := (LinearMap.proj k).comp B
  let V := widthPlane v w
  by_cases hz : ∀ (X : Square) (Y : Rect), Y ∈ V → squarePair (A i) X * B Y i = 0
  · exact ⟨b i, 0, hz, by simp [b]⟩
  obtain ⟨c, hc⟩ := hspan
  have he := (h A B C J v w hvw V rfl hm).2 hJ (A i) ((b i).comp V.subtype) c
    (fun X Y => hc X Submodule.mem_top Y Y.property)
  rcases he with ha | hb | ⟨j, hj, ha, hb⟩
  · exact (hz (by simp [ha, squarePair])).elim
  · exfalso
    apply hz
    intro X Y hY
    have hy : B Y i = 0 := DFunLike.congr_fun hb ⟨Y, hY⟩
    rw [hy, mul_zero]
  · refine ⟨b i - b j, Pi.single j 1, ?_, ?_⟩
    · intro X Y hY
      have hy : B Y i = B Y j := hb ⟨Y, hY⟩
      simp [b, hy]
    · intro X Y
      rw [Finset.sum_eq_single j]
      · simp [b, ha, mul_sub]
      · intro k _ hkj
        simp [hkj]
      · exact fun hn => (hn hj).elim

/-- On the discarded outputs the coefficients of the survivors vanish by
independence. Only the corrected products outside the optimal minor remain. -/
private theorem recover_discarded (h : PairBounds) {v w : Wide}
    (hvw : LinearIndependent K ![v, w]) {A : Labels} {B C C' : Code} {J : Slots}
    (ht : Identities A B C) (hm : Minor A B C' J ⊤ (widthPlane v w)) (hJ : J.card = 15)
    (hspan : ∀ i, ∃ c : Word, ∀ X ∈ (⊤ : Submodule K Square), ∀ Y ∈ widthPlane v w,
      squarePair (A i) X * B Y i = ∑ j ∈ J, c j * squarePair (A j) X * B Y j)
    (T : Submodule K Rect)
    (hz : ∀ (X : Square) (Y : Rect), Y ∈ widthPlane v w → ∀ Z ∈ T, tensor X Y Z = 0) :
    ∃ D : Code, ∀ (X : Square) (Y : Rect), ∀ Z ∈ T,
      ∑ i ∈ Jᶜ, squarePair (A i) X * D Y i * C Z i = tensor X Y Z := by
  choose d e hzero hsplit using fun i => split_product h hvw hm hJ i (hspan i)
  let D : Code := LinearMap.pi d
  refine ⟨D, ?_⟩
  intro X Y Z hZ
  let c : Word := fun j => C Z j + ∑ i ∈ Jᶜ, e i j * C Z i
  have decomp (X : Square) (Y : Rect) :
      tensor X Y Z = (∑ i ∈ Jᶜ, squarePair (A i) X * D Y i * C Z i) +
        ∑ j ∈ J, squarePair (A j) X * B Y j * c j := by
    have hout : (∑ i ∈ Jᶜ, squarePair (A i) X * B Y i * C Z i) =
        (∑ i ∈ Jᶜ, squarePair (A i) X * D Y i * C Z i) +
        ∑ j ∈ J, squarePair (A j) X * B Y j * (∑ i ∈ Jᶜ, e i j * C Z i) := by
      calc
        _ = ∑ i ∈ Jᶜ, (squarePair (A i) X * D Y i +
            ∑ j ∈ J, squarePair (A j) X * B Y j * e i j) * C Z i :=
          Finset.sum_congr rfl (fun i _ => congrArg (fun t => t * C Z i) (hsplit i X Y))
        _ = _ := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm (s := Jᶜ) (t := J)]
    rw [← minor_of_identities ht X Submodule.mem_top Y Submodule.mem_top Z,
      ← Finset.sum_add_sum_compl J, hout]
    simp only [c, mul_add, Finset.sum_add_distrib]
    ac_rfl
  have hrel (X : Square) (Y : Rect) (hY : Y ∈ widthPlane v w) :
      ∑ j ∈ J, squarePair (A j) X * B Y j * c j = 0 := by
    have hd : ∑ i ∈ Jᶜ, squarePair (A i) X * D Y i * C Z i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact mul_eq_zero_of_left (hzero i X Y hY) _
    simpa only [hz X Y hY Z hZ, hd, zero_add] using (decomp X Y).symm
  have hc := pair_independent h hvw hm hJ c hrel
  have hj : ∑ j ∈ J, squarePair (A j) X * B Y j * c j = 0 :=
    Finset.sum_eq_zero (fun j hj => mul_eq_zero_of_right _ (hc j hj))
  rw [decomp, hj, add_zero]

/-- Output tests with each row in the span of the two discarded directions. -/
private def liftCols (v w : Wide) : TwoRect →ₗ[K] Rect :=
  (Matrix.of ![v, w]).vecMulLinear.compLeft (Fin 3)

private def evalCols (v w : Wide) : Rect →ₗ[K] TwoRect :=
  (Matrix.of ![v, w]).mulVecLin.compLeft (Fin 3)

private theorem dim_liftCols {v w : Wide} (hvw : LinearIndependent K ![v, w]) :
    dim (LinearMap.range (liftCols v w)) = 6 := by
  have hi : Function.Injective (liftCols v w) := by
    intro Y Z he
    funext j
    exact (Matrix.vecMul_injective_iff.mpr hvw) (congrFun he j)
  rw [dim, LinearMap.finrank_range_of_inj hi, Module.finrank_pi_fintype]
  simp

private theorem evalCols_onto {v w : Wide} (hvw : LinearIndependent K ![v, w]) :
    LinearMap.range (evalCols v w) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have hd := (evalCols v w).finrank_range_add_finrank_ker
  change Module.finrank K (LinearMap.range (evalCols v w)) + dim (widthPlane v w) =
    Module.finrank K Rect at hd
  rw [dim_widthPlane hvw, Module.finrank_pi_fintype] at hd
  rw [Module.finrank_pi_fintype]
  simp at hd ⊢
  omega

private theorem tensor_dot (X : Square) (Y Z : Rect) :
    tensor X Y Z = ∑ j, ∑ t, X j t * dotProduct (Y t) (Z j) := by
  simp only [tensor, dotProduct, Finset.mul_sum, mul_assoc]

private theorem tensor_liftCols (v w : Wide) (X : Square) (Y : Rect) (Z : TwoRect) :
    tensor X Y (liftCols v w Z) = ∑ j, ∑ t, X j t * dotProduct (evalCols v w Y t) (Z j) := by
  have hp (j t : Fin 3) : dotProduct (Y t) (liftCols v w Z j) =
      dotProduct (evalCols v w Y t) (Z j) := by
    rw [dotProduct_comm (Y t), dotProduct_comm (evalCols v w Y t)]
    exact (Matrix.dotProduct_mulVec (Z j) (Matrix.of ![v, w]) (Y t)).symm
  simp only [tensor_dot, hp]

private def firstTwo : Rect →ₗ[K] TwoRect where
  toFun Y t k := Y t (Fin.castAdd 2 k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Use a right inverse of the row pairings to realize an ordinary two-column
minor, even when the discarded width plane meets its orthogonal complement. -/
private theorem discarded_bound (h : PairBounds) {v w : Wide}
    (hvw : LinearIndependent K ![v, w]) {A : Labels} {B C : Code} {J : Slots}
    (hm : ∀ (X : Square) (Y : Rect), ∀ Z ∈ LinearMap.range (liftCols v w),
      ∑ i ∈ J, squarePair (A i) X * B Y i * C Z i = tensor X Y Z) :
    15 ≤ J.card := by
  obtain ⟨G, hG⟩ := (evalCols v w).exists_rightInverse_of_surjective (evalCols_onto hvw)
  let a : Wide := Pi.single 2 1
  let b : Wide := Pi.single 3 1
  have hab : LinearIndependent K ![a, b] := by
    apply linearIndependent_fin2.mpr
    constructor
    · intro e
      have he := congrFun e 3
      simp [b] at he
    · intro t e
      have he := congrFun e 2
      simp [a, b] at he
  let B' := B.comp (G.comp firstTwo)
  let C' := C.comp ((liftCols v w).comp firstTwo)
  have hminor : Minor A B' C' J ⊤ (widthPlane a b) := by
    intro X _ Y hY Z
    have hp (t j : Fin 3) : dotProduct (firstTwo Y t) (firstTwo Z j) =
        dotProduct (Y t) (Z j) := by
      have hy := (mem_widthPlane a b Y).mp hY t
      simp only [a, b, dotProduct_single_one] at hy
      simp [dotProduct, Fin.sum_univ_two, Fin.sum_univ_four, firstTwo, hy.1, hy.2]
    have he : evalCols v w (G (firstTwo Y)) = firstTwo Y := DFunLike.congr_fun hG (firstTwo Y)
    change (∑ i ∈ J, squarePair (A i) X * B (G (firstTwo Y)) i * C (liftCols v w (firstTwo Z)) i) = _
    rw [hm X _ _ ⟨firstTwo Z, rfl⟩, tensor_liftCols, he, tensor_dot]
    simp only [hp]
  exact (h A B' C' J a b hab _ rfl hminor).1

/-- Seven silent sites with one short output dimension force an optimal
two-column minor and leave twelve products to recover the discarded columns. -/
theorem width_plane_seven_impossible {A : Labels} {B C : Code} (ht : Identities A B C)
    (h : PairBounds) {v w : Wide} (hvw : LinearIndependent K ![v, w]) {I : Slots}
    (hI : I.card = 7) (hkill : widthPlane v w ≤ onSlots B Iᶜ)
    (hshort : dim (onSlots C I) ≤ 1) : False := by
  let T := LinearMap.range (liftCols v w)
  have hz (X : Square) (Y : Rect) (hY : Y ∈ widthPlane v w) (Z : Rect) (hZ : Z ∈ T) :
      tensor X Y Z = 0 := by
    obtain ⟨W, rfl⟩ := hZ
    have he : evalCols v w Y = 0 := hY
    simp [tensor_liftCols, he]
  obtain ⟨J, C', hm, hsize, hspan⟩ :=
    substitute_span ht I ⊤ (widthPlane v w) T (Or.inr hkill) (fun X _ => hz X)
  have hT : dim T = 6 := dim_liftCols hvw
  have hsmall : dim (onSlots C I ⊓ T) ≤ 1 :=
    (Submodule.finrank_mono inf_le_left).trans hshort
  have hlow := (h A B C' J v w hvw _ rfl hm).1
  have hJ : J.card = 15 := by omega
  obtain ⟨D, hD⟩ := recover_discarded h hvw ht hm hJ hspan T hz
  have hrest := discarded_bound h hvw hD
  rw [Finset.card_compl, Fintype.card_fin, hJ] at hrest
  omega

/-- At most six input coordinates vanish on any width plane at output distance six. -/
theorem plane_six {A : Labels} {B C : Code} (ht : Identities A B C)
    (hc : distance6 C) (h : PairBounds) : planeSix B := by
  intro v w hvw S hS
  by_contra! hn
  obtain ⟨I, hIS, hI⟩ := Finset.exists_subset_card_eq (show 7 ≤ S.card by omega)
  have hkill : widthPlane v w ≤ onSlots B Iᶜ := by
    intro Y hY i hi
    exact hS hY i (Finset.notMem_compl.mpr (hIS (Finset.notMem_compl.mp hi)))
  exact width_plane_seven_impossible ht h hvw hI hkill (seven_slots hc hI)

end Lower28
