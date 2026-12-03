module
public import Lower28.Basic

@[expose] public section

open scoped BigOperators

namespace Lower28

open LinearMap (ker range)

private lemma rect_finrank : Module.finrank K Rect = 12 := by
  change Module.finrank K (Fin 3 → Wide) = 12
  rw [Module.finrank_pi_fintype]
  simp [Wide]

private lemma evalRow_surjective {p : Vec} (hp : p ≠ 0) :
    Function.Surjective (evalRow p) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  change p i ≠ 0 at hi
  intro v
  refine ⟨fun t j => if t = i then (p i)⁻¹ * v j else 0, ?_⟩
  funext j
  change (∑ t, p t * (if t = i then (p i)⁻¹ * v j else 0)) = v j
  simp [mul_ite, ← mul_assoc, hi]

/-- A nonzero row imposes one independent constraint in each of the four columns. -/
lemma plane_dim {p : Vec} (hp : p ≠ 0) : dim (plane p) = 8 := by
  have h := (evalRow p).finrank_range_add_finrank_ker
  have hw : Module.finrank K Wide = 4 := by simp [Wide]
  rw [LinearMap.range_eq_top.mpr (evalRow_surjective hp), finrank_top, hw, rect_finrank] at h
  change Module.finrank K (ker (evalRow p)) = 8
  omega

private def projectCode (H : Slots) (L : Code) : Rect →ₗ[K] (H → K) where
  toFun Y i := L Y i
  map_add' Y Z := by ext i; simp
  map_smul' a Y := by ext i; simp

private lemma projectCode_ker (H : Slots) (L : Code) :
    ker (projectCode H L) = onSlots L Hᶜ := by
  ext Y
  change (fun i : H => L Y i) = 0 ↔ ∀ i, i ∉ Hᶜ → L Y i = 0
  simp only [funext_iff, Pi.zero_apply, Subtype.forall, Finset.notMem_compl]

/-- Requiring the codeword to vanish on `I` imposes at most `I.card` independent constraints. -/
lemma erase_bound (L : Code) (I : Slots) : 12 ≤ I.card + dim (onSlots L Iᶜ) := by
  have h := (projectCode I L).finrank_range_add_finrank_ker
  rw [projectCode_ker, rect_finrank] at h
  have hle := (range (projectCode I L)).finrank_le
  rw [Module.finrank_pi, Fintype.card_coe] at hle
  unfold dim
  omega

private lemma dot_hits (w : Word) (B C : Code) (Y Z : Rect) :
    dotProduct (projectCode (hits w) B Y) (projectCode (hits w) C Z) =
      ∑ i, w i * B Y i * C Z i := by
  change (∑ i : hits w, B Y i * C Z i) = _
  rw [Finset.sum_coe_sort (hits w) (fun i => B Y i * C Z i), hits, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases eq_zero_or_one_of_sq_eq_self (ZMod.pow_card (w i)) with hi | hi <;> simp [hi]

/-- On restricting `f` to `U`, its kernel retains its dimension and its image
lies in the annihilator of the range of `g`. -/
private lemma sylvester {H : Slots}
    (f : Rect →ₗ[K] Module.Dual K (H → K)) (g : Rect →ₗ[K] (H → K))
    (U : Submodule K Rect) (hf : ker f ≤ U)
    (hzero : ∀ Y ∈ U, ∀ Z : Rect, f Y (g Z) = 0) :
    dim U + 12 ≤ H.card + dim (ker f) + dim (ker g) := by
  have hle : range (f.domRestrict U) ≤ (range g).dualAnnihilator := by
    rintro _ ⟨Y, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨Z, rfl⟩
    exact hzero Y Y.property Z
  have hmono := Submodule.finrank_mono hle
  have hr := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict, (Submodule.comapSubtypeEquivOfLe hf).finrank_eq] at hr
  have hs := g.finrank_range_add_finrank_ker
  rw [rect_finrank] at hs
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (range g)
  rw [Module.finrank_pi, Fintype.card_coe] at hd
  unfold dim
  omega

/-- The row identity at `x` factors through the dot product on its hit coordinates. -/
lemma scalar {p x : Vec} {α : Row} {B C : Code}
    (hp : p ≠ 0) (hx : x ≠ 0) (ht : RowIdentity p α B C) :
    let J := (hits (response α x))ᶜ
    4 ≤ wt (response α x) ∧
      20 ≤ wt (response α x) + dim (onSlots B J) + dim (onSlots C J) ∧
      onSlots B J ≤ plane x ∧ onSlots C J ≤ plane p := by
  let H := hits (response α x)
  let f : Rect →ₗ[K] Module.Dual K (H → K) :=
    (dotProductBilin K K).comp (projectCode H B)
  let g := projectCode H C
  have hpair (Y Z : Rect) : f Y (g Z) = dotProduct (evalRow x Y) (evalRow p Z) :=
    (dot_hits (response α x) B C Y Z).trans (ht x Y Z)
  have hfker : ker f = onSlots B Hᶜ := by
    rw [← projectCode_ker H B]
    ext Y
    change f Y = 0 ↔ projectCode H B Y = 0
    rw [LinearMap.ext_iff]
    exact dotProduct_eq_zero_iff
  have hgker : ker g = onSlots C Hᶜ := projectCode_ker H C
  have hB : ker f ≤ plane x := by
    intro Y hY
    change f Y = 0 at hY
    change evalRow x Y = 0
    apply dotProduct_eq_zero
    intro v
    obtain ⟨Z, rfl⟩ := evalRow_surjective hp v
    rw [← hpair, hY, LinearMap.zero_apply]
  have hC : ker g ≤ plane p := by
    intro Z hZ
    change g Z = 0 at hZ
    change evalRow p Z = 0
    apply dotProduct_eq_zero
    intro v
    obtain ⟨Y, rfl⟩ := evalRow_surjective hx v
    rw [dotProduct_comm, ← hpair, hZ, map_zero]
  have hlow := sylvester f g (plane x) hB (by
    intro Y hY Z
    rw [hpair, show evalRow x Y = 0 from hY, zero_dotProduct])
  rw [plane_dim hx, hfker, hgker] at hlow
  rw [hfker] at hB
  rw [hgker] at hC
  have hfour : 4 ≤ H.card := by
    have hb : dim (onSlots B Hᶜ) ≤ dim (plane x) := Submodule.finrank_mono hB
    rw [plane_dim hx] at hb
    have := erase_bound B H
    omega
  exact ⟨hfour, hlow, hB, hC⟩

end Lower28
