module
public import Lower28.Minors

@[expose] public section

open scoped BigOperators

namespace Lower28

private def squareValues (A : Labels) (I : Slots) : Square →ₗ[K] (I → K) where
  toFun X i := squarePair (A i) X
  map_add' X Y := by ext i; simp [squarePair, mul_add, Finset.sum_add_distrib]
  map_smul' a X := by ext i; simp [squarePair, mul_left_comm, Finset.mul_sum]

/-- Testing a single entry of Y recovers a column pairing of X with u. -/
private theorem rowCut_of_vanishing {u : Vec} {v : Wide} (hv : v ≠ 0) {X : Square}
    (h : ∀ Y : Rect, tensor X Y (lineMap u v) = 0) : X ∈ rowCut u := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  intro t
  have he : (∑ j, X j t * (u j * v k)) = 0 := by
    simpa [tensor, lineMap, mul_ite, ite_mul] using
      h (fun r l => if l = k then if r = t then 1 else 0 else 0)
  simp_rw [← mul_assoc, mul_comm (X _ t) (u _), ← Finset.sum_mul] at he
  exact (mul_eq_zero.mp he).resolve_right hk

/-- On the support of a pure output, both input kernels lie in the
corresponding cuts. The active square evaluations on the row cut annihilate
the active rectangular evaluations, bounding the sum of the two ranks. -/
theorem pure_subrank {A : Labels} {B C : Code} (ht : Identities A B C)
    {u : Vec} {v : Wide} (hu : u ≠ 0) (hv : v ≠ 0) :
    let I := hits (C (lineMap u v))
    aCut A I ≤ rowCut u ∧ onSlots B Iᶜ ≤ colCut v ∧
      18 ≤ I.card + Module.finrank K (aCut A I) + dim (onSlots B Iᶜ) := by
  let Z := lineMap u v
  let I := hits (C Z)
  let f : Square →ₗ[K] Module.Dual K (I → K) :=
    (dotProductBilin K K).comp (squareValues A I)
  let g : Rect →ₗ[K] (I → K) := LinearMap.pi fun i : I => (LinearMap.proj i.val).comp B
  have hpair (X : Square) (Y : Rect) : f X (g Y) = tensor X Y Z := by
    rw [← minor_of_identities ht X (by simp) Y (by simp) Z]
    change (∑ i : I, squarePair (A i) X * B Y i) = _
    rw [Finset.sum_coe_sort I (fun i => squarePair (A i) X * B Y i)]
    unfold I hits
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases eq_zero_or_one_of_sq_eq_self (ZMod.pow_card (C Z i)) with hi | hi <;> simp [hi]
  have hfker : LinearMap.ker f = aCut A I := by
    ext X
    change f X = 0 ↔ ∀ i ∈ I, squarePair (A i) X = 0
    rw [LinearMap.ext_iff]
    change (∀ y, dotProduct (squareValues A I X) y = 0) ↔ _
    rw [dotProduct_eq_zero_iff]
    change (fun i : I => squarePair (A i) X) = 0 ↔ _
    simp only [funext_iff, Pi.zero_apply, Subtype.forall]
  have hgker : LinearMap.ker g = onSlots B Iᶜ := by
    ext Y
    change (fun i : I => B Y i) = 0 ↔ ∀ i, i ∉ Iᶜ → B Y i = 0
    simp only [funext_iff, Pi.zero_apply, Subtype.forall, Finset.notMem_compl]
  have ha : LinearMap.ker f ≤ rowCut u := by
    intro X hX
    apply rowCut_of_vanishing hv
    intro Y
    rw [← hpair, show f X = 0 from hX, LinearMap.zero_apply]
  have hb : onSlots B Iᶜ ≤ colCut v := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
    intro Y hY
    apply (mem_widthPlane v v Y).mpr
    intro t
    have he := opposite_rows_orthogonal ht hY t j
    change dotProduct (Y t) (u j • v) = 0 at he
    rw [dotProduct_smul, smul_eq_mul] at he
    have h := (mul_eq_zero.mp he).resolve_left hj
    exact ⟨h, h⟩
  have hle : LinearMap.range (f.domRestrict (rowCut u)) ≤ (LinearMap.range g).dualAnnihilator := by
    rintro _ ⟨X, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨Y, rfl⟩
    exact (hpair X Y).trans (tensor_rowCut X.property ⟨v, rfl⟩ Y)
  have hmono := Submodule.finrank_mono hle
  have hr := (f.domRestrict (rowCut u)).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict, (Submodule.comapSubtypeEquivOfLe ha).finrank_eq,
    hfker, dim_rowCut hu] at hr
  have hs := g.finrank_range_add_finrank_ker
  have hrect : Module.finrank K Rect = 12 := by
    rw [Module.finrank_pi_fintype]
    simp [Wide]
  rw [hgker, hrect] at hs
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range g)
  rw [Module.finrank_pi, Fintype.card_coe] at hd
  rw [hfker] at ha
  refine ⟨ha, hb, ?_⟩
  change 18 ≤ I.card + Module.finrank K (aCut A I) + Module.finrank K (onSlots B Iᶜ)
  omega

end Lower28
