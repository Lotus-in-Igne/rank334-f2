module
public import Lower28.Basic
public import Lower28.Capacity
public import Lower28.Scalar
public import Lower28.Fibre

@[expose] public section

open scoped BigOperators

namespace Lower28

open LinearMap (ker range)
open Module (finrank)

private def normals (x : Vec) : Finset Vec :=
  Finset.univ.filter (fun v => dotProduct v x = 0)

private lemma card_normals : ∀ x : Vec, x ≠ 0 → (normals x).card = 4 := by
  decide +kernel

private lemma cut_line : ∀ x v : Vec, x ≠ 0 → v ≠ 0 → dotProduct v x = 0 →
    ∃ y : Vec, dotProduct v y = 0 ∧
      ∀ w : Vec, dotProduct w x = 0 → dotProduct w y = 0 → w = 0 ∨ w = v := by
  decide +kernel

private def slotForm (B : Code) (I : Slots) : Rect →ₗ[K] Module.Dual K (I → K) :=
  (dotProductBilin K K).comp ((LinearMap.funLeft K K (fun i : I => i.val)).comp B)

-- The relations are coefficient vectors on I annihilated by every restricted B word.
private abbrev relations (B : Code) (I : Slots) : Submodule K (I → K) :=
  (range (slotForm B I)).dualCoannihilator

private lemma relations_dim (B : Code) (I : Slots) (hb : distance8 B) (hi : I.card = 15) :
    finrank K (relations B I) ≤ 5 := by
  have hker : ker (slotForm B I) = onSlots B Iᶜ := by
    ext Y
    change slotForm B I Y = 0 ↔ ∀ i, i ∉ Iᶜ → B Y i = 0
    rw [LinearMap.ext_iff]
    change (∀ w : I → K, dotProduct (fun i : I => B Y i) w = 0) ↔ _
    rw [dotProduct_eq_zero_iff]
    simp only [funext_iff, Pi.zero_apply, Subtype.forall, Finset.notMem_compl]
  have hc : (Iᶜ).card = 12 := by simp [Finset.card_compl, hi]
  have hk := capacity B Iᶜ hb
  rw [hc] at hk
  change finrank K (onSlots B Iᶜ) ≤ 2 at hk
  have hrect : finrank K Rect = 12 := by
    rw [Module.finrank_pi_fintype]
    simp [Wide]
  have hr := (slotForm B I).finrank_range_add_finrank_ker
  rw [hker, hrect] at hr
  have ha := Subspace.finrank_add_finrank_dualCoannihilator_eq (range (slotForm B I))
  rw [Module.finrank_pi, Fintype.card_coe, hi] at ha
  unfold relations
  omega

private def masked (α : Row) (C : Code) (I : Slots) (y : Vec) :
    onSlots C I →ₗ[K] (I → K) where
  toFun Z i := response α y i * C (Z : Rect) i
  map_add' Z W := by ext i; simp [mul_add]
  map_smul' a Z := by ext i; simp [mul_left_comm]

private lemma masked_mem {p : Vec} {α : Row} {B C : Code} {I : Slots}
    (ht : RowIdentity p α B C) (hp : onSlots C I ≤ plane p)
    (y : Vec) (Z : onSlots C I) : masked α C I y Z ∈ relations B I := by
  rw [relations, Submodule.mem_dualCoannihilator]
  rintro _ ⟨Y, rfl⟩
  change (∑ i : I, B Y i * (response α y i * C (Z : Rect) i)) = 0
  let t : Fin 27 → K := fun i => response α y i * B Y i * C (Z : Rect) i
  calc
    _ = ∑ i : I, t i := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [t]
      ac_rfl
    _ = ∑ i ∈ I, t i := Finset.sum_coe_sort I t
    _ = ∑ i, t i := Finset.sum_subset (Finset.subset_univ _) (by
      intro i _ hi
      simp [t, Z.property i hi])
    _ = 0 := by
      dsimp only [t]
      rw [ht, show evalRow p (Z : Rect) = 0 from hp Z.property, dotProduct_zero]

-- Apply rank-nullity to f and to g followed by the quotient by the image of f.
-- The latter kernel consists of Z for which g Z agrees with some f W.
private lemma two_map_bound {U : Submodule K Rect} {V : Type*}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f g : U →ₗ[K] V) (S T : Submodule K Rect)
    (hS : ∀ Z : U, f Z = 0 → (Z : Rect) ∈ S)
    (hT : ∀ Z W : U, f W = g Z → (Z : Rect) ∈ T) :
    2 * dim U ≤ finrank K V + dim S + dim T := by
  have hker : (ker f).map U.subtype ≤ S := by
    rintro _ ⟨Z, hz, rfl⟩
    exact hS Z hz
  have hpre : ((range f).comap g).map U.subtype ≤ T := by
    rintro _ ⟨Z, ⟨W, hw⟩, rfl⟩
    exact hT Z W hw
  have hk := Submodule.finrank_mono hker
  have hl := Submodule.finrank_mono hpre
  rw [Submodule.finrank_map_subtype_eq] at hk hl
  have hf := f.finrank_range_add_finrank_ker
  have hg := ((range f).mkQ.comp g).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at hg
  have hr := (range ((range f).mkQ.comp g)).finrank_le
  have hq := (range f).finrank_quotient_add_finrank
  unfold dim
  omega

private lemma cap_le_one {n : ℕ} (hn : n < 12) : cap n ≤ 1 := by
  simp only [cap, if_pos hn]
  split <;> omega

-- The response for y kills precisely the labels 0 and v on I. The response
-- for z detects v, so agreement of the two relations forces zeros on its group.
private lemma group_bound {p x v : Vec} {α : Row} {B C : Code} {I : Slots}
    (hx : x ≠ 0) (hv : v ≠ 0) (hvx : dotProduct v x = 0)
    (ht : RowIdentity p α B C) (hc : distance8 C) (hf : (fibre α v).card ≤ 9)
    (hplane : onSlots C I ≤ plane p) (horth : ∀ i ∈ I, dotProduct (α i) x = 0)
    (hi : I.card = 15) (hd : 4 ≤ dim (onSlots C I)) (hr : finrank K (relations B I) ≤ 5) :
    (I.filter (fun i => α i = v)).card ≤ 3 := by
  obtain ⟨y, hy, hcut⟩ := cut_line x v hx hv hvx
  obtain ⟨z, hz⟩ : ∃ z : Vec, dotProduct v z ≠ 0 := by
    by_contra! h
    exact hv (dotProduct_eq_zero v h)
  let J := I.filter (fun i => α i = v)
  let R (w : Vec) : onSlots C I →ₗ[K] relations B I :=
    LinearMap.codRestrict (relations B I) (masked α C I w) (masked_mem ht hplane w)
  have hker (Z : onSlots C I) (he : R y Z = 0) : (Z : Rect) ∈ onSlots C (fibre α v) := by
    intro i hnot
    by_cases hm : i ∈ I
    · have hval := congrArg (fun a : relations B I => a.val ⟨i, hm⟩) he
      change response α y i * C (Z : Rect) i = 0 at hval
      apply (mul_eq_zero.mp hval).resolve_left
      intro hzero
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut (α i) (horth i hm) hzero⟩)
    · exact Z.property i hm
  have hpre (Z W : onSlots C I) (he : R y W = R z Z) : (Z : Rect) ∈ onSlots C (I \ J) := by
    intro i hnot
    by_cases hm : i ∈ I
    · have hv' : α i = v := by simpa [J, hm] using hnot
      have hval := congrArg (fun a : relations B I => a.val ⟨i, hm⟩) he
      change response α y i * C (W : Rect) i = response α z i * C (Z : Rect) i at hval
      simp only [response, hv', hy, zero_mul] at hval
      exact (mul_eq_zero.mp hval.symm).resolve_left hz
    · exact Z.property i hm
  have hdim := two_map_bound (R y) (R z) (onSlots C (fibre α v)) (onSlots C (I \ J)) hker hpre
  have hk := (capacity C (fibre α v) hc).trans (cap_le_one (by omega))
  have hlen : 12 ≤ (I \ J).card := by
    by_contra! hshort
    have hsmall := (capacity C (I \ J) hc).trans (cap_le_one hshort)
    omega
  have hsplit := Finset.card_sdiff_add_card_eq_card (show J ⊆ I from Finset.filter_subset _ _)
  change J.card ≤ 3
  omega

/-- A subcode supported on at most 15 zeros of a nonzero response has dimension
at most three under the given bounds on the label fibres. -/
theorem direct_small {p x : Vec} {α : Row} {B C : Code}
    (hp : p ≠ 0) (hx : x ≠ 0) (ht : RowIdentity p α B C)
    (hb : distance8 B) (hc : distance8 C) (hm : (fibre α 0).card ≤ 5)
    (hf : ∀ v ≠ 0, (fibre α v).card ≤ 9) {I : Slots}
    (hi : I ⊆ (hits (response α x))ᶜ) (hs : I.card ≤ 15) : dim (onSlots C I) ≤ 3 := by
  by_contra! hd
  have h15 : I.card = 15 := by
    have hcap := capacity C I hc
    unfold cap at hcap
    split_ifs at hcap <;> omega
  have hplane : onSlots C I ≤ plane p := by
    refine le_trans ?_ (scalar hp hx ht).2.2.2
    intro Z hZ i hn
    exact hZ i (fun hm => hn (hi hm))
  have horth (i : Fin 27) (hm : i ∈ I) : dotProduct (α i) x = 0 := by
    simpa [hits, response] using hi hm
  have hr := relations_dim B I hb h15
  let J (v : Vec) := I.filter (fun i => α i = v)
  have hzero : (J 0).card ≤ 5 := by
    refine (Finset.card_le_card ?_).trans hm
    intro i hi'
    simpa [fibre] using (Finset.mem_filter.mp hi').2
  have h0 : 0 ∈ normals x := by simp [normals]
  have hcount : I.card = ∑ v ∈ normals x, (J v).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro i hi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, horth i hi'⟩
  rw [← Finset.add_sum_erase _ _ h0] at hcount
  have hrest : (∑ v ∈ (normals x).erase 0, (J v).card) ≤ 9 := by
    calc
      _ ≤ ∑ _ ∈ (normals x).erase 0, 3 := by
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨hne, hvx⟩ := Finset.mem_erase.mp hv
        exact group_bound hx hne (Finset.mem_filter.mp hvx).2 ht hc (hf v hne)
          hplane horth h15 hd hr
      _ = 9 := by simp [h0, card_normals x hx]
  omega

end Lower28
