module
public import Lower28.InnerRigid

@[expose] public section

open scoped BigOperators
namespace Lower28

private theorem product_basis {M : Type*} [AddCommGroup M] [Module K M]
    (f : Fin 27 → M) (J : Slots) :
    ∃ P ⊆ J, LinearIndepOn K f (P : Set (Fin 27)) ∧
      ∀ i ∈ J, ∃ c : Word, f i = ∑ j ∈ P, c j • f j := by
  classical
  obtain ⟨P, hPJ, _, hspan, hind⟩ := exists_linearIndepOn_extension (linearIndepOn_empty K f)
    (Set.empty_subset (J : Set (Fin 27)))
  lift P to Finset (Fin 27) using P.toFinite
  refine ⟨P, hPJ, hind, ?_⟩
  intro i hi
  obtain ⟨c, hc⟩ := (Fintype.mem_span_image_iff_exists_fun K).mp (hspan ⟨i, hi, rfl⟩)
  let d : Word := fun j => if hj : j ∈ P then c ⟨j, hj⟩ else 0
  refine ⟨d, ?_⟩
  rw [← Finset.sum_coe_sort P, ← hc]
  apply Finset.sum_congr rfl
  intro j _
  simp [d]

private def outerTest (x t : Vec) : Square := fun r s => x r * t s

private theorem pair_outerTest (A : Labels) (t x : Vec) (i : Fin 27) :
    squarePair (A i) (outerTest x t) = response (project (flip A) t) x i := by
  simp only [squarePair, outerTest, response, project, flip, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

private theorem cube_outerTest (t x : Vec) (Y Z : Square) :
    cubeTensor (outerTest x t) Y Z =
      ∑ r, ∑ k, x r * (∑ s, t s * Y s k) * Z r k := by
  simp only [cubeTensor, outerTest, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl (fun r _ => Finset.sum_comm)

/-- The row tests give relations on the cut, but remain independent on any
larger input space. -/
private theorem inner_relations {A : Labels} {B C : SC} {J : Slots} {t : Vec}
    (hm : CubeMinor A B C J (rowCut t)) (x : Vec) :
    ∑ i ∈ J, response (project (flip A) t) x i • productBC t B C i = 0 := by
  funext Y Z
  have hy : ∀ k, ∑ s, t s * (Y : Square) s k = 0 := Y.property
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, productBC, Pi.zero_apply,
    pair_outerTest, cube_outerTest, hy, mul_zero, zero_mul, Finset.sum_const_zero, mul_assoc]
    using hm (outerTest x t) Y Y.property Z

private theorem inner_detects {A : Labels} {B C : SC} {J : Slots} {t : Vec} (ht : t ≠ 0)
    {W : Submodule K Square} (hd : 7 ≤ Module.finrank K W) (hm : CubeMinor A B C J W)
    (x : Vec) (hx : ∀ i ∈ J, response (project (flip A) t) x i = 0) : x = 0 := by
  by_contra hn
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hn
  have hle : W ≤ rowCut t := by
    intro Y hY k
    let Z : Square := fun i j => if i = r then if j = k then 1 else 0 else 0
    have hzero : cubeTensor (outerTest x t) Y Z = 0 := by
      rw [← hm _ Y hY Z]
      exact Finset.sum_eq_zero fun i hi => by rw [pair_outerTest, hx i hi, zero_mul, zero_mul]
    have he : x r * (∑ s, t s * Y s k) = 0 := by
      simpa [cube_outerTest, Z, mul_ite] using hzero
    exact (mul_eq_zero.mp he).resolve_left hr
  have hdim := Submodule.finrank_mono hle
  rw [dim_rowCut ht] at hdim
  omega

/-- Values on the nonbasis sites determine every coefficient of a relation. -/
private theorem three_exterior {M : Type*} [AddCommGroup M] [Module K M]
    {f : Fin 27 → M} {J P : Slots} (hPJ : P ⊆ J) (hind : LinearIndepOn K f (P : Set (Fin 27)))
    (α : Row) (hrel : ∀ x : Vec, ∑ i ∈ J, response α x i • f i = 0)
    (hdet : ∀ x : Vec, (∀ i ∈ J, response α x i = 0) → x = 0) : 3 ≤ (J \ P).card := by
  let R := J \ P
  let F : Vec →ₗ[K] (R → K) := LinearMap.pi fun i : R => dotProductBilin K K (α i.val)
  have hker : ∀ x, F x = 0 → x = 0 := by
    intro x hx
    have hr : ∀ i ∈ R, response α x i = 0 := fun i hi => congrFun hx ⟨i, hi⟩
    have hs : ∑ i ∈ P, response α x i • f i = 0 := by
      rw [Finset.sum_subset hPJ, hrel]
      intro i hi hn
      rw [hr i (Finset.mem_sdiff.mpr ⟨hi, hn⟩), zero_smul]
    apply hdet x
    intro i hi
    by_cases hp : i ∈ P
    · exact linearIndepOn_finset_iff.mp hind _ hs i hp
    · exact hr i (Finset.mem_sdiff.mpr ⟨hi, hp⟩)
  have hinj : Function.Injective F := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hker)
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Vec, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] using hd

/-- A basis product with no duplicate outside the basis has coefficient
zero in every relation. Each exterior site can duplicate at most one basis site. -/
private theorem silent_basis_sites {M : Type*} [AddCommGroup M] [Module K M]
    {f : Fin 27 → M} {J P : Slots} (hPJ : P ⊆ J) (hind : LinearIndepOn K f (P : Set (Fin 27)))
    (α : Row) (hrel : ∀ x : Vec, ∑ i ∈ J, response α x i • f i = 0)
    (hrigid : ∀ i ∈ J, f i = 0 ∨ ∃ j ∈ P, f i = f j) :
    P.card - (J \ P).card ≤ (fibre α 0).card := by
  classical
  have hrep (i : Fin 27) : ∃ j, i ∈ J → f i = 0 ∨ j ∈ P ∧ f i = f j := by
    by_cases hi : i ∈ J
    · rcases hrigid i hi with hz | ⟨j, hj, he⟩
      · exact ⟨i, fun _ => Or.inl hz⟩
      · exact ⟨j, fun _ => Or.inr ⟨hj, he⟩⟩
    · exact ⟨i, fun h => (hi h).elim⟩
  choose g hg using hrep
  let D := (J \ P).image g
  have hsub : P \ D ⊆ fibre α 0 := by
    intro k hk
    obtain ⟨hkP, hkD⟩ := Finset.mem_sdiff.mp hk
    let U := Submodule.span K (f '' ((P : Set (Fin 27)) \ {k}))
    have hother (i : Fin 27) (hi : i ∈ J.erase k) : f i ∈ U := by
      obtain ⟨hne, hiJ⟩ := Finset.mem_erase.mp hi
      by_cases hiP : i ∈ P
      · exact Submodule.subset_span ⟨i, ⟨hiP, hne⟩, rfl⟩
      rcases hg i hiJ with hz | ⟨hgP, he⟩
      · rw [hz]
        exact U.zero_mem
      · have hne : g i ≠ k := fun e =>
          hkD (Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hiJ, hiP⟩, e⟩)
        exact Submodule.subset_span ⟨g i, ⟨hgP, hne⟩, he.symm⟩
    have hz : α k = 0 := by
      apply dotProduct_eq_zero
      intro x
      change response α x k = 0
      by_contra hn
      have he : response α x k = 1 := (show ∀ a : K, a ≠ 0 → a = 1 by decide) _ hn
      have hsum := hrel x
      rw [← Finset.sum_erase_add _ _ (hPJ hkP), he, one_smul] at hsum
      apply hind.notMem_span hkP
      rw [eq_neg_of_add_eq_zero_right hsum]
      exact U.neg_mem (U.sum_mem fun i hi => U.smul_mem _ (hother i hi))
    simp [fibre, hz]
  have hd : D.card ≤ (J \ P).card := Finset.card_image_le
  exact (Nat.sub_le_sub_left hd P.card).trans
    ((Finset.le_card_sdiff D P).trans (Finset.card_le_card hsub))

/-- An eighteen-term cube restriction containing a two-inner block forces
at least twelve square labels to vanish on its missing inner direction. -/
theorem inner_silents {A : Labels} {B C : SC} {J : Slots} {t : Vec} (ht : t ≠ 0)
    (hpair : PairBounds) {W : Submodule K Square} (hW : rowCut t ≤ W)
    (hd : 7 ≤ Module.finrank K W) (hm : CubeMinor A B C J W) (hs : J.card ≤ 18) :
    12 ≤ (fibre (project (flip A) t) 0).card := by
  have hcut : CubeMinor A B C J (rowCut t) := fun X Y hY => hm X Y (hW hY)
  obtain ⟨P, hPJ, hind, hspan⟩ := product_basis (productBC t B C) J
  have hrel := inner_relations hcut
  have hthree := three_exterior hPJ hind (project (flip A) t) hrel (inner_detects ht hd hm)
  have hcount := Finset.card_sdiff_add_card_eq_card hPJ
  have hsmall : P.card ≤ 15 := by omega
  obtain ⟨h15, hrigid⟩ := inner_rigid ht hpair hcut hspan hsmall
  have hsilent := silent_basis_sites hPJ hind (project (flip A) t) hrel hrigid
  omega

end Lower28
