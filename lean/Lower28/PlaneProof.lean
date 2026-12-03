module
public import Lower28.Distance
public import Lower28.Few
public import Lower28.SoftCapacity

@[expose] public section

namespace Lower28

/-- Three geometric bounds to be derived by restricting the multiplication. -/
structure Profile (B : Code) : Prop where
  test : pureEight B
  line : widthLineCap2 B
  width : planeSix B

theorem six_of_pure {A : Labels} {B C : Code} (ht : Identities A B C)
    (hc : pureEight C) : distance6 C := by
  intro Z hZ
  by_cases he : ∃ u, Z ∈ pure u
  · obtain ⟨u, hu⟩ := he
    exact le_trans (by decide) (hc u Z hu hZ)
  · push Not at he
    exact wt_ge_six_of_nonpure ht he

private theorem short_nonpure {C : Code} (hc : pureEight C) {Z : Rect}
    (hn : Z ≠ 0) (hw : wt (C Z) < 8) : ∀ u, Z ∉ pure u :=
  fun u hu => Nat.not_le.mpr hw (hc u Z hu hn)

private theorem few_of_profile {A : Labels} {B C : Code} (ht : Identities A B C)
    (hb : Profile B) (hc : Profile C) {p : Vec} (hp : p ≠ 0) : planeFew C p := by
  apply plane_few hp (ht p) (six_of_pure ht hc.test) _ (overlap ht hb.width hb.line hc.test)
  intro Z hz hn hw
  obtain ⟨_, _, _, h⟩ := small_silent ht hb.width (short_nonpure hc.test hn hw) (by omega)
  exact h p hz

private theorem full_of_profile {A : Labels} {B C : Code} (ht : Identities A B C)
    (hb : Profile B) (hc : Profile C) : fullLine C := by
  have hs : ∀ p ≠ 0, (fibre (project A p) 0).card ≤ 7 := by
    intro p hp
    exact soft_seven hp (ht p) hb.test (six_of_pure (transpose_identities ht) hb.test)
      (fun I => capacity_soft C p I (six_of_pure ht hc.test) (few_of_profile ht hb hc hp))
  intro u hu I hi
  by_contra hn
  have h16 : I.card ≤ 16 := by omega
  obtain ⟨hi', P, hp⟩ := short_pivots_pure ht hc.test hs hu hi h16
  exact no_dominant ht hs hu hi' (pivots_dominant_pure hc.test hs h16 hp)

private theorem nine_of_profile {A : Labels} {B C : Code} (ht : Identities A B C)
    (hb : Profile B) (hc : Profile C) {p : Vec} (hp : p ≠ 0)
    (v : Vec) (hv : v ≠ 0) : (fibre (project A p) v).card ≤ 9 := by
  let I := fibre (project A p) v
  have hcap (J : Slots) := capacity_soft C p J (six_of_pure ht hc.test) (few_of_profile ht hb hc hp)
  have hs := soft_fibre_sizes hp (ht p) hb.test hcap hv
  change I.card ≤ 9 ∨ I.card = 15 ∨ I.card = 16 at hs
  rcases hs with hl | hl
  · exact hl
  have hf := full_of_profile (transpose_identities ht) hc hb
  have hu : onSlots B I ≤ pure v := fibre_pure hp hv (ht p)
  have hd : dim (onSlots B I) ≤ 3 := by
    by_contra hn
    have h4 : dim (pure v) ≤ dim (onSlots B I) := by rw [pure_dim hv]; omega
    have he := Submodule.eq_of_le_of_finrank_le hu h4
    have := hf v hv I he.ge
    omega
  have hN : I.card ≤ 7 + dim (onSlots B I) + dim (onSlots C I ⊓ plane p) :=
    fibre_bound hp hv (ht p)
  have hx := hcap I
  rcases hl with he | he <;> norm_num [he, softCap, cap] at hx <;> omega

/-- If a rank-two light test exists, its six positions are the entire silent
set. Each scalar test then leaves fifteen slots, where the light test
strictly reduces the dimension allowed by the binary length bound. -/
theorem distance_of_profile {A : Labels} {B C : Code} (ht : Identities A B C)
    (hb : Profile B) (hc : Profile C) : distance8 C := by
  intro Z hn
  by_contra! hw
  have h6 := six_of_pure ht hc.test
  obtain ⟨p, hp, hZ, hall⟩ := small_silent ht hb.width (short_nonpure hc.test hn hw) (by omega)
  let α := project A p
  have hi : Z ∈ onSlots C (fibre α 0) := hall p hZ
  have hsub : hits (C Z) ⊆ fibre α 0 := by
    intro i hi'
    by_contra he
    exact (Finset.mem_filter.mp hi').2 (hi i he)
  have hf : ∀ v ≠ 0, (fibre α v).card ≤ 9 := nine_of_profile ht hb hc hp
  have hm := at_most_six hf
  have hl := h6 Z hn
  have hh : wt (C Z) ≤ (fibre α 0).card := Finset.card_le_card hsub
  have hm6 : (fibre α 0).card = 6 := by omega
  have hw6 : wt (C Z) = 6 := by omega
  have h12 := balanced_six hf hm6 p hp
  let I := (hits (response α p))ᶜ
  have hI : I.card = 15 := by
    rw [show I = (hits (response α p))ᶜ from rfl, Finset.card_compl, Fintype.card_fin]
    change 27 - wt (response α p) = 15
    omega
  obtain ⟨_, hs, hB, hC⟩ := scalar hp hp (ht p)
  change 20 ≤ wt (response α p) + dim (onSlots B I) + dim (onSlots C I) at hs
  change onSlots B I ≤ plane p at hB
  change onSlots C I ≤ plane p at hC
  have hz : Z ∈ onSlots C I ⊓ plane p := by
    refine ⟨fun i he => hi i ?_, hZ⟩
    intro he'
    have h0 : α i = 0 := by simpa [fibre] using he'
    exact he (by simp [I, hits, response, h0])
  have hd := soft_strict C p I h6 (few_of_profile ht hb hc hp) hI hz hn hw6
  have he := capacity_soft B p I (six_of_pure (transpose_identities ht) hb.test)
    (few_of_profile (transpose_identities ht) hc hb hp)
  rw [inf_eq_left.mpr hB, hI, show softCap 15 = 4 by decide] at he
  rw [inf_eq_left.mpr hC] at hd
  omega

theorem exclude_profile {A : Labels} {B C : Code} (ht : Identities A B C)
    (hb : Profile B) (hc : Profile C) : False :=
  exclude_distance8 ht (distance_of_profile (transpose_identities ht) hc hb)
    (distance_of_profile ht hb hc)

end Lower28
