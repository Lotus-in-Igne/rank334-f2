module
public import Lower28.Geo

@[expose] public section

open scoped BigOperators

namespace Lower28

private def axis (j : Fin 4) : Wide := Pi.single j 1

private def pairPlane := widthPlane (axis 2) (axis 3)

private theorem axes_independent : LinearIndependent K ![axis 2, axis 3] := by
  apply linearIndependent_fin2.mpr
  constructor
  · intro h
    simpa [axis] using congrFun h 3
  · intro a h
    simpa [axis] using congrFun h 2

private theorem mem_pairPlane (Y : Rect) :
    Y ∈ pairPlane ↔ ∀ r, Y r 2 = 0 ∧ Y r 3 = 0 := by
  simp [pairPlane, mem_widthPlane, axis]

/-- Read the first two widths into the free coordinates. At a unit
pivot of t the remaining coordinate enforces orthogonality to t.
Using t = 0 instead gives the dual lift with zero pivot coordinate. -/
private def liftPair (p : Fin 3) (t : Vec) : Wide →ₗ[K] Vec where
  toFun z := p.insertNth (-(t (p.succAbove 0) * z 0 + t (p.succAbove 1) * z 1))
    (fun k : Fin 2 => z k.castSucc.castSucc)
  map_add' x y := by
    funext j
    cases j using p.succAboveCases <;> simp
    ring
  map_smul' a x := by
    funext j
    cases j using p.succAboveCases <;> simp
    ring

private def innerInput (p : Fin 3) (t : Vec) : Rect →ₗ[K] Square where
  toFun Y j k := liftPair p t (Y k) j
  map_add' Y Z := by ext; simp
  map_smul' a Y := by ext; simp

private def innerOutput (p : Fin 3) : Rect →ₗ[K] Square :=
  (liftPair p 0).compLeft (Fin 3)

private theorem innerInput_mem {p : Fin 3} {t : Vec} (hp : t p = 1) (Y : Rect) :
    innerInput p t Y ∈ rowCut t := by
  intro k
  change (∑ j, t j * liftPair p t (Y k) j) = 0
  rw [Fin.sum_univ_succAbove _ p, Fin.sum_univ_two]
  simp only [liftPair, LinearMap.coe_mk, AddHom.coe_mk, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, hp, one_mul]
  exact neg_add_cancel _

private theorem innerInput_onto {p : Fin 3} {t : Vec} (hp : t p = 1) (Y : rowCut t) :
    ∃ R : pairPlane, innerInput p t R = Y.val := by
  let R : Rect := fun k => ![Y.val (p.succAbove 0) k, Y.val (p.succAbove 1) k, 0, 0]
  have hR : R ∈ pairPlane := (mem_pairPlane R).mpr fun _ => ⟨rfl, rfl⟩
  refine ⟨⟨R, hR⟩, ?_⟩
  funext j k
  change liftPair p t (R k) j = _
  cases j using p.succAboveCases
  · have he := Y.property k
    rw [Fin.sum_univ_succAbove _ p, hp, one_mul, Fin.sum_univ_two] at he
    simpa [liftPair, R] using (eq_neg_of_add_eq_zero_left he).symm
  · rename_i l
    fin_cases l <;> simp [liftPair, R]

/-- Rotate the square output Z to the square input. The transposed
right input and the dual output lift preserve their inner pairing. -/
private theorem rotate_inner (p : Fin 3) (t : Vec) (Z : Square) (Y : pairPlane) (X : Rect) :
    cubeTensor (innerOutput p X) (innerInput p t Y) Z = tensor Z Y X := by
  unfold cubeTensor tensor
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  change (∑ j, liftPair p 0 (X i) j * liftPair p t (Y.val k) j * Z i k) = _
  obtain ⟨h2, h3⟩ := (mem_pairPlane _).mp Y.property k
  rw [Fin.sum_univ_succAbove _ p, Fin.sum_univ_two, Fin.sum_univ_four]
  simp [liftPair, h2, h3]
  ring

private def cell (j k : Fin 3) : Square :=
  fun r s => if s = k then if r = j then 1 else 0 else 0

private def outputLabels (C : SC) : Labels := fun i j k => C (cell j k) i

private theorem outputLabels_pair (C : SC) (i : Fin 27) (Z : Square) :
    squarePair (outputLabels C i) Z = C Z i := by
  have hz : Z = ∑ j, ∑ k, Z j k • cell j k := by
    ext r s
    simp [Finset.sum_apply, cell, mul_ite]
  conv_rhs => rw [hz]
  simp [squarePair, outputLabels, map_sum, Finset.sum_apply, mul_comm]

/-- Transfer the coefficients of the projected products to the output slot. -/
private def recombine (A : Labels) (J : Slots) (d : Fin 27 → Word) : SC where
  toFun X j := ∑ i ∈ J, squarePair (A i) X * d i j
  map_add' X Y := by ext j; simp [squarePair, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' a X := by ext j; simp [squarePair, mul_left_comm, mul_assoc, ← Finset.mul_sum]

/-- A spanning family of at most fifteen projected products is optimal.
Every original projected product is zero or one of the selected products. -/
theorem inner_rigid {A : Labels} {B C : SC} {J P : Slots} {t : Vec} (ht : t ≠ 0)
    (hpair : PairBounds) (hm : CubeMinor A B C J (rowCut t))
    (hP : ∀ i ∈ J, ∃ c : Word, productBC t B C i = ∑ j ∈ P, c j • productBC t B C j)
    (hs : P.card ≤ 15) :
    P.card = 15 ∧ ∀ i ∈ J, productBC t B C i = 0 ∨
      ∃ j ∈ P, productBC t B C i = productBC t B C j := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp ht
  have hp1 : t p = 1 := (eq_zero_or_one_of_sq_eq_self (ZMod.pow_card (t p))).resolve_left hp
  choose! d hd using hP
  let A' := outputLabels C
  let B' := B.comp (innerInput p t)
  let C' := (recombine A J d).comp (innerOutput p)
  let F (Y : pairPlane) : rowCut t := ⟨innerInput p t Y, innerInput_mem hp1 Y⟩
  have hF : Function.Surjective F := by
    intro Y
    obtain ⟨R, hR⟩ := innerInput_onto hp1 Y
    exact ⟨R, Subtype.ext hR⟩
  have hmap (i : Fin 27) (Y : pairPlane) (Z : Square) :
      productBC t B C i (F Y) Z = squarePair (A' i) Z * B' Y i := by
    rw [show squarePair (A' i) Z = C Z i from outputLabels_pair C i Z]
    exact mul_comm _ _
  have hprod (i : Fin 27) (hi : i ∈ J) (Z : Square) (Y : pairPlane) :
      squarePair (A' i) Z * B' Y i =
        ∑ j ∈ P, d i j * squarePair (A' j) Z * B' Y j := by
    have he := congrFun (congrFun (hd i hi) (F Y)) Z
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hmap, mul_assoc] using he
  have hminor : Minor A' B' C' P ⊤ pairPlane := by
    intro Z _ Y hY X
    rw [← rotate_inner p t Z ⟨Y, hY⟩ X,
      ← hm (innerOutput p X) (innerInput p t Y) (innerInput_mem hp1 Y) Z]
    change (∑ j ∈ P, squarePair (A' j) Z * B' Y j *
      (∑ i ∈ J, squarePair (A i) (innerOutput p X) * d i j)) = _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = squarePair (A i) (innerOutput p X) *
          (∑ j ∈ P, d i j * squarePair (A' j) Z * B' Y j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [← hprod i hi Z ⟨Y, hY⟩, ← hmap i ⟨Y, hY⟩ Z]
        exact (mul_assoc _ _ _).symm
  obtain ⟨hlow, hrigid⟩ := hpair A' B' C' P _ _ axes_independent pairPlane rfl hminor
  have hsize : P.card = 15 := le_antisymm hs hlow
  refine ⟨hsize, fun i hi => ?_⟩
  let b := ((LinearMap.proj i).comp B').domRestrict pairPlane
  rcases hrigid hsize (A' i) b (d i) (hprod i hi) with ha | hb | ⟨j, hj, ha, hb⟩
  · left
    funext Y Z
    obtain ⟨R, rfl⟩ := hF Y
    simp [hmap, ha, squarePair]
  · left
    funext Y Z
    obtain ⟨R, rfl⟩ := hF Y
    have hi0 : B' R i = 0 := DFunLike.congr_fun hb R
    simp [hmap, hi0]
  · refine Or.inr ⟨j, hj, ?_⟩
    funext Y Z
    obtain ⟨R, rfl⟩ := hF Y
    rw [hmap, hmap, ha, show B' R i = B' R j from hb R]

end Lower28
