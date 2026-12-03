module
public import Lower28.Opposite
public import Lower28.Scalar
public import Lower28.Weak

@[expose] public section

open scoped BigOperators

namespace Lower28

/-- At most six coordinates of B vanish on the entire width plane. -/
def planeSix (B : Code) : Prop :=
  ∀ (v w : Wide), LinearIndependent K ![v, w] →
    ∀ I : Slots, widthPlane v w ≤ onSlots B Iᶜ → I.card ≤ 6

/-- Each row of an opposite input pairs trivially with the row span of Z.
The three rows thus embed the opposite subspace into three copies of its annihilator. -/
theorem wt_ge_three_mul_row_rank {A : Labels} {B C : Code} (ht : Identities A B C)
    (Z : Rect) : 3 * Module.finrank K (Submodule.span K (Set.range Z)) ≤ wt (C Z) := by
  let W := Submodule.span K (Set.range Z)
  let U := onSlots B (hits (C Z))ᶜ
  let f (r : Fin 3) : U →ₗ[K] Module.Dual K Wide :=
    (dotProductBilin K K).comp ((LinearMap.proj r).comp U.subtype)
  have hf (r : Fin 3) (Y : U) : f r Y ∈ W.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    change W ≤ LinearMap.ker (f r Y)
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    exact opposite_rows_orthogonal ht Y.property r s
  let g : U →ₗ[K] (Fin 3 → W.dualAnnihilator) :=
    LinearMap.pi fun r => LinearMap.codRestrict W.dualAnnihilator (f r) (hf r)
  have hg : Function.Injective g := by
    intro X Y h
    apply Subtype.ext
    funext r
    apply dotProduct_eq
    intro w
    exact congrArg (fun d : W.dualAnnihilator => d.val w) (congrFun h r)
  have hdim := LinearMap.finrank_le_finrank_of_injective hg
  haveI : Module.Free K W.dualAnnihilator := Module.Free.of_divisionRing K _
  haveI : Module.Finite K W.dualAnnihilator := inferInstance
  rw [Module.finrank_pi_fintype] at hdim
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdim
  have hdual := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_pi, Fintype.card_fin] at hdual
  have hlow : 12 ≤ wt (C Z) + Module.finrank K U := erase_bound B (hits (C Z))
  change 3 * Module.finrank K W ≤ wt (C Z)
  omega

theorem wt_ge_three {A : Labels} {B C : Code} (ht : Identities A B C)
    {Z : Rect} (hZ : Z ≠ 0) : 3 ≤ wt (C Z) := by
  have hpos : 1 ≤ Module.finrank K (Submodule.span K (Set.range Z)) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro hbot
    apply hZ
    funext r
    have hr : Z r ∈ Submodule.span K (Set.range Z) := Submodule.subset_span ⟨r, rfl⟩
    rwa [hbot, Submodule.mem_bot] at hr
  have := wt_ge_three_mul_row_rank ht Z
  omega

theorem wt_ge_nine_of_independent {A : Labels} {B C : Code} (ht : Identities A B C)
    {Z : Rect} (hZ : LinearIndependent K Z) : 9 ≤ wt (C Z) := by
  have h := wt_ge_three_mul_row_rank ht Z
  rw [finrank_span_eq_card hZ, Fintype.card_fin] at h
  exact h

theorem exists_plane_of_wt_lt_nine {A : Labels} {B C : Code} (ht : Identities A B C)
    {Z : Rect} (hw : wt (C Z) < 9) : ∃ p : Vec, p ≠ 0 ∧ Z ∈ plane p := by
  have hn : ¬ LinearIndependent K Z := fun h => (not_le.mpr hw) (wt_ge_nine_of_independent ht h)
  obtain ⟨p, hp, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  refine ⟨p, fun h => hi (congrFun h i), ?_⟩
  change (Matrix.of Z).vecMul p = 0
  rw [Matrix.vecMul_eq_sum]
  exact hp

private theorem opposite_le_widthPlane {A : Labels} {B C : Code} (ht : Identities A B C)
    (Z : Rect) (r s : Fin 3) :
    onSlots B (hits (C Z))ᶜ ≤ widthPlane (Z r) (Z s) := by
  intro Y hY
  exact (mem_widthPlane _ _ _).mpr fun t =>
    ⟨opposite_rows_orthogonal ht hY t r, opposite_rows_orthogonal ht hY t s⟩

theorem wt_ge_six_of_nonpure {A : Labels} {B C : Code} (ht : Identities A B C)
    {Z : Rect} (hZ : ∀ u : Vec, Z ∉ pure u) : 6 ≤ wt (C Z) := by
  obtain ⟨r, s, hrs⟩ := independent_rows_of_nonpure hZ
  have hd : dim (onSlots B (hits (C Z))ᶜ) ≤ dim (widthPlane (Z r) (Z s)) :=
    Submodule.finrank_mono (opposite_le_widthPlane ht Z r s)
  rw [dim_widthPlane hrs] at hd
  have := erase_bound B (hits (C Z))
  unfold wt
  omega

theorem distance6_of_pureEight {A : Labels} {B C : Code} (ht : Identities A B C)
    (hC : pureEight C) : distance6 C := by
  intro Z hn
  by_cases hz : ∃ u : Vec, Z ∈ pure u
  · obtain ⟨u, hu⟩ := hz
    exact le_trans (by decide) (hC u Z hu hn)
  · push Not at hz
    exact wt_ge_six_of_nonpure ht hz

/-- At weight six the six row constraints exhaust the active coordinates. -/
theorem tight_width {A : Labels} {B C : Code} (ht : Identities A B C)
    {Z : Rect} (hZ : ∀ u : Vec, Z ∉ pure u) (hw : wt (C Z) = 6) :
    ∃ v w : Wide, LinearIndependent K ![v, w] ∧
      widthPlane v w ≤ onSlots B (hits (C Z))ᶜ := by
  obtain ⟨r, s, hrs⟩ := independent_rows_of_nonpure hZ
  have hd := dim_widthPlane hrs
  have hl := erase_bound B (hits (C Z))
  unfold wt at hw
  have heq : onSlots B (hits (C Z))ᶜ = widthPlane (Z r) (Z s) := by
    apply Submodule.eq_of_le_of_finrank_le (opposite_le_widthPlane ht Z r s)
    change dim (widthPlane (Z r) (Z s)) ≤ dim (onSlots B (hits (C Z))ᶜ)
    omega
  exact ⟨Z r, Z s, hrs, heq.ge⟩

/-- If the active B coordinates impose independent constraints, each active
square label vanishes at p. Otherwise the row identity makes one constraint redundant. -/
private theorem silent_of_full_rank {p : Vec} {α : Row} {B C : Code} {Z : Rect}
    (ht : RowIdentity p α B C) (hz : Z ∈ plane p)
    (hfull : wt (C Z) + dim (onSlots B (hits (C Z))ᶜ) ≤ 12) :
    hits (C Z) ⊆ fibre α 0 := by
  let I := hits (C Z)
  change I.card + dim (onSlots B Iᶜ) ≤ 12 at hfull
  intro i hi
  suffices hs : α i = 0 by simp [fibre, hs]
  by_contra hn
  have hle : onSlots B (I.erase i)ᶜ ≤ onSlots B Iᶜ := by
    intro Y hY k hk
    by_cases hki : k = i
    · subst k
      by_contra hb
      apply hn
      apply dotProduct_eq_zero
      intro x
      have he := ht x Y Z
      rw [show evalRow p Z = 0 from hz, dotProduct_zero, Finset.sum_eq_single i] at he
      · have hc : C Z i ≠ 0 := (Finset.mem_filter.mp hi).2
        exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hc)).resolve_right hb
      · intro j _ hji
        by_cases hc : C Z j = 0
        · simp [hc]
        · have hj : B Y j = 0 := hY j (by simp [I, hits, hji, hc])
          simp [hj]
      · simp
    · exact hY k (by simp [hki, Finset.notMem_compl.mp hk])
  have hmono : dim (onSlots B (I.erase i)ᶜ) ≤ dim (onSlots B Iᶜ) :=
    Submodule.finrank_mono hle
  have hlow := erase_bound B (I.erase i)
  have hcard : (I.erase i).card + 1 = I.card := Finset.card_erase_add_one hi
  omega

/-- Every row direction killing Z kills the square labels on its support,
unless all seven active B coordinates vanish on a single width plane. -/
theorem light_nonpure_all_planes {A : Labels} {B C : Code} (ht : Identities A B C)
    {Z : Rect} (hZ : ∀ u : Vec, Z ∉ pure u) (hw : wt (C Z) ≤ 7) :
    (∃ p : Vec, p ≠ 0 ∧ Z ∈ plane p ∧
      ∀ p' : Vec, Z ∈ plane p' → Z ∈ onSlots C (fibre (project A p') 0)) ∨
      (wt (C Z) = 7 ∧ ∃ r s : Fin 3, LinearIndependent K ![Z r, Z s] ∧
        onSlots B (hits (C Z))ᶜ = widthPlane (Z r) (Z s)) := by
  by_cases hfull : wt (C Z) + dim (onSlots B (hits (C Z))ᶜ) ≤ 12
  · obtain ⟨p, hp, hz⟩ := exists_plane_of_wt_lt_nine ht (Z := Z) (by omega)
    refine Or.inl ⟨p, hp, hz, fun p' hz' i hi => ?_⟩
    by_contra hhit
    exact hi (silent_of_full_rank (ht p') hz' hfull (by simp [hits, hhit]))
  · obtain ⟨r, s, hrs⟩ := independent_rows_of_nonpure hZ
    have hle := opposite_le_widthPlane ht Z r s
    have hd : dim (onSlots B (hits (C Z))ᶜ) ≤ dim (widthPlane (Z r) (Z s)) :=
      Submodule.finrank_mono hle
    have hplane := dim_widthPlane hrs
    right
    refine ⟨by omega, r, s, hrs, Submodule.eq_of_le_of_finrank_le hle ?_⟩
    change dim (widthPlane (Z r) (Z s)) ≤ dim (onSlots B (hits (C Z))ᶜ)
    omega

theorem small_silent {A : Labels} {B C : Code} (ht : Identities A B C) (h6 : planeSix B)
    {Z : Rect} (hZ : ∀ u : Vec, Z ∉ pure u) (hw : wt (C Z) ≤ 7) :
    ∃ p : Vec, p ≠ 0 ∧ Z ∈ plane p ∧
      ∀ p' : Vec, Z ∈ plane p' → Z ∈ onSlots C (fibre (project A p') 0) := by
  rcases light_nonpure_all_planes ht hZ hw with hs | ⟨h7, r, s, hrs, heq⟩
  · exact hs
  · have hsize : wt (C Z) ≤ 6 := h6 _ _ hrs (hits (C Z)) heq.ge
    omega

theorem light_nonpure_hits {A : Labels} {B C : Code} (ht : Identities A B C)
    {Z : Rect} (hZ : ∀ u : Vec, Z ∉ pure u) (hw : wt (C Z) ≤ 7) :
    (∃ p : Vec, p ≠ 0 ∧ Z ∈ plane p ∧ hits (C Z) ⊆ fibre (project A p) 0) ∨
      (wt (C Z) = 7 ∧ ∃ r s : Fin 3, LinearIndependent K ![Z r, Z s] ∧
        onSlots B (hits (C Z))ᶜ = widthPlane (Z r) (Z s)) := by
  rcases light_nonpure_all_planes ht hZ hw with ⟨p, hp, hz, hs⟩ | hwidth
  · refine Or.inl ⟨p, hp, hz, fun i hi => ?_⟩
    by_contra hn
    exact (Finset.mem_filter.mp hi).2 (hs p hz i hn)
  · exact Or.inr hwidth

theorem light_nonpure {A : Labels} {B C : Code} (ht : Identities A B C)
    {Z : Rect} (hZ : ∀ u : Vec, Z ∉ pure u) (hw : wt (C Z) ≤ 7) :
    (∃ p : Vec, p ≠ 0 ∧ 6 ≤ (fibre (project A p) 0).card) ∨
      (∃ v w : Wide, LinearIndependent K ![v, w] ∧
        ∃ I : Slots, 7 ≤ I.card ∧ widthPlane v w ≤ onSlots B Iᶜ) := by
  rcases light_nonpure_hits ht hZ hw with ⟨p, hp, _, hsub⟩ | ⟨h7, r, s, hrs, heq⟩
  · exact Or.inl ⟨p, hp, (wt_ge_six_of_nonpure ht hZ).trans (Finset.card_le_card hsub)⟩
  · exact Or.inr ⟨Z r, Z s, hrs, hits (C Z), h7.ge, heq.ge⟩

/-- Under the width cap, only two configurations on a silent fibre can
support a light word. The opposite space fills the width plane at weight
six and is a hyperplane inside it at weight seven. -/
theorem distance8_of_width_profiles {A : Labels} {B C : Code} (ht : Identities A B C)
    (hC : pureEight C) (h6 : planeSix B)
    (hexcl : ∀ (p : Vec), p ≠ 0 → ∀ (v w : Wide), LinearIndependent K ![v, w] →
      ∀ I : Slots, I ⊆ fibre (project A p) 0 → onSlots B Iᶜ ≤ widthPlane v w →
        (I.card = 6 → onSlots B Iᶜ ≠ widthPlane v w) ∧
        (I.card = 7 → dim (onSlots B Iᶜ) ≠ 5)) : distance8 C := by
  intro Z hn
  by_contra! hlight
  have hZ (u : Vec) : Z ∉ pure u := fun hu => (not_le.mpr hlight) (hC u Z hu hn)
  let I := hits (C Z)
  have hlow : 6 ≤ I.card := wt_ge_six_of_nonpure ht hZ
  have hhigh : I.card ≤ 7 := by change wt (C Z) ≤ 7; omega
  rcases light_nonpure_hits ht hZ hhigh with ⟨p, hp, _, hsub⟩ | ⟨h7, r, s, hrs, heq⟩
  · obtain ⟨r, s, hrs⟩ := independent_rows_of_nonpure hZ
    have hle : onSlots B Iᶜ ≤ widthPlane (Z r) (Z s) := opposite_le_widthPlane ht Z r s
    obtain ⟨hsix, hseven⟩ := hexcl p hp _ _ hrs I hsub hle
    by_cases heq : onSlots B Iᶜ = widthPlane (Z r) (Z s)
    · have := h6 _ _ hrs I heq.ge
      exact hsix (by omega) heq
    · have hd : dim (onSlots B Iᶜ) < dim (widthPlane (Z r) (Z s)) :=
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle heq)
      rw [dim_widthPlane hrs] at hd
      have := erase_bound B I
      exact hseven (by omega) (by omega)
  · have : wt (C Z) ≤ 6 := h6 _ _ hrs I heq.ge
    omega

end Lower28
