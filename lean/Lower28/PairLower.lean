module
public import Lower28.Geo

@[expose] public section

open scoped BigOperators

namespace Lower28

private def firstColumns : Square →ₗ[K] TwoRect where
  toFun Y j k := Y j k.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def pairPart (X Y Z : Square) : K :=
  ∑ i, ∑ j, X i j * dotProduct (firstColumns Y j) (firstColumns Z i)

private def lastEntry : Square →ₗ[K] K where
  toFun Y := Y 2 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem point_dimension : Module.finrank K (LinearMap.ker lastEntry) = 8 := by
  have hs : Function.Surjective lastEntry := fun a => ⟨fun _ _ => a, rfl⟩
  have hr := lastEntry.finrank_range_add_finrank_ker
  have hd : Module.finrank K Square = 9 := by
    rw [Module.finrank_pi_fintype]
    simp [Vec]
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, hd] at hr
  omega

private def extraTerm (X Y Z : Square) (q : Fin 3 × Fin 2) : K :=
  X q.1 q.2.castSucc * Y q.2.castSucc 2 * Z q.1 2

/-- When the bottom-right entry of Y vanishes, the last column contributes
one term for each of the three output rows and two remaining inner indices. -/
private theorem split_cube (X Y Z : Square) (hY : Y 2 2 = 0) :
    cubeTensor X Y Z = pairPart X Y Z + ∑ q, extraTerm X Y Z q := by
  unfold cubeTensor pairPart
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [dotProduct, firstColumns, extraTerm, Fin.sum_univ_three, Fin.sum_univ_two, hY]
  ring

/-- On fresh slots, read a specified entry from the last column. -/
private def withLastColumn (D : SC) (P : Slots) (r : P → Fin 3) : SC where
  toFun X s := if h : s ∈ P then X (r ⟨s, h⟩) 2 else D X s
  map_add' X Y := by ext s; by_cases h : s ∈ P <;> simp [h]
  map_smul' a X := by ext s; by_cases h : s ∈ P <;> simp [h]

/-- Extend a two-column formula on J by six terms on disjoint slots. -/
private theorem lower_pair_part (hp : CubePoint) {A : Labels} {B C : SC} {J : Slots}
    (hpair : ∀ X Y Z, ∑ s ∈ J, squarePair (A s) X * B Y s * C Z s = pairPart X Y Z) :
    15 ≤ J.card := by
  by_contra! hsmall
  have havail : 6 ≤ Jᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨P, hP, hsize⟩ := Finset.exists_subset_card_eq havail
  have hdis : Disjoint J P := Finset.disjoint_left.mpr fun _ hj hs =>
    (Finset.mem_compl.mp (hP hs)) hj
  let e : P ≃ (Fin 3 × Fin 2) := Fintype.equivOfCardEq (by simp [hsize])
  let A' : Labels := fun s => if h : s ∈ P then
    fun i j => if j = (e ⟨s, h⟩).2.castSucc then if i = (e ⟨s, h⟩).1 then 1 else 0 else 0
    else A s
  let B' := withLastColumn B P fun s => (e s).2.castSucc
  let C' := withLastColumn C P fun s => (e s).1
  have hm : CubeMinor A' B' C' (J ∪ P) (LinearMap.ker lastEntry) := by
    intro X Y hY Z
    rw [Finset.sum_union hdis, split_cube X Y Z hY]
    apply congrArg₂ (· + ·)
    · rw [← hpair X Y Z]
      apply Finset.sum_congr rfl
      intro s hs
      have hn : s ∉ P := Finset.disjoint_left.mp hdis hs
      simp [A', B', C', withLastColumn, hn]
    · rw [← Finset.sum_coe_sort P, ← e.sum_comp (extraTerm X Y Z)]
      apply Finset.sum_congr rfl
      intro s _
      simp [A', B', C', withLastColumn, s.property, squarePair, ite_mul, extraTerm]
  have hlow := hp A' B' C' (J ∪ P) (LinearMap.ker lastEntry) point_dimension.ge hm
  rw [Finset.card_union_of_disjoint hdis, hsize] at hlow
  omega

/-- The numerical lower bound in `PairBounds` follows from the cubic
point bound. A linear section of the output chart restores the two widths. -/
theorem pair_lower_of_point (hp : CubePoint) {A : Labels} {B C : Code} {J : Slots}
    {v w : Wide} (hvw : LinearIndependent K ![v, w])
    (hm : Minor A B C J ⊤ (widthPlane v w)) : 15 ≤ J.card := by
  obtain ⟨E, F, hE, hF, hpair⟩ := widthPlane_restriction hvw
  obtain ⟨D, hD⟩ := F.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hF)
  have hsec (Z : TwoRect) : F (D Z) = Z := DFunLike.congr_fun hD Z
  apply lower_pair_part hp (A := A) (B := (B.comp E).comp firstColumns)
    (C := (C.comp D).comp firstColumns)
  intro X Y Z
  calc
    _ = tensor X (E (firstColumns Y)) (D (firstColumns Z)) :=
      hm X (by simp) _ (hE (firstColumns Y)) (D (firstColumns Z))
    _ = pairPart X Y Z := by
      simp only [tensor, mul_assoc, ← Finset.mul_sum]
      change (∑ i, ∑ j, X i j * dotProduct (E (firstColumns Y) j) (D (firstColumns Z) i)) = _
      simp only [hpair, hsec, pairPart]

end Lower28
