module
public import Lower28.PencilGeometry
public import Lower28.PencilFano

@[expose] public section
namespace Lower28.Pencil
open scoped BigOperators Classical

private theorem remove_one (F : FourCase) :
    ∃ V : Submodule K Rect, V ≤ pure F.u ∧ dim V = 3 ∧ lineMap F.u F.v ∉ V := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < F.active.card by rw [F.card_active]; decide)
  let P := pure F.u
  let f : P →ₗ[K] K := (LinearMap.proj i).comp (F.C.comp P.subtype)
  have hn : f ≠ 0 := by
    intro he
    have z := DFunLike.congr_fun he (⟨lineMap F.u F.v, F.v, rfl⟩ : P)
    exact (Finset.mem_filter.mp hi).2 z
  refine ⟨(LinearMap.ker f).map P.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rw [dim, Submodule.finrank_map_subtype_eq]
    have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
    have hp : Module.finrank K P = 4 := pure_dim F.hu
    omega
  · rintro ⟨x, hx, he⟩
    apply (Finset.mem_filter.mp hi).2
    rw [← he]
    exact hx

private theorem compare_dim (U V P : Submodule K Rect)
    (hu : U ≤ P) (hv : V ≤ P) (hd : dim P = 4) (he : dim V = 3) :
    dim U - 1 ≤ Module.finrank K (U.comap V.subtype) := by
  have hm : (U.comap V.subtype).map V.subtype = U ⊓ V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.property⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x, hy⟩, hx, rfl⟩
  rw [← Submodule.finrank_map_subtype_eq V (U.comap V.subtype), hm]
  have hle := Submodule.finrank_mono (sup_le hu hv)
  have h := Submodule.finrank_sup_add_finrank_inf_eq U V
  unfold dim at *
  omega

private theorem support_sum (L : Code) (Y Z : Rect) (I : Slots) :
    hits (L (Y + Z)) \ I =
      ((hits (L Y) \ I) \ (hits (L Z) \ I)) ∪ ((hits (L Z) \ I) \ (hits (L Y) \ I)) := by
  ext i
  by_cases hi : i ∈ I
  · simp [hi]
  simp only [Finset.mem_sdiff, Finset.mem_union, hi, not_false_eq_true, and_true, hits,
    Finset.mem_filter, Finset.mem_univ, true_and, map_add, Pi.add_apply]
  exact (show ∀ a b : K, a + b ≠ 0 ↔ (a ≠ 0 ∧ ¬b ≠ 0) ∨ (b ≠ 0 ∧ ¬a ≠ 0) by decide) _ _

/-- Removing a fixed active coordinate represents the quotient by the
four-word. Every remaining nonzero direction uses seven or more exterior
sites. Its incidence set is precisely the set of rank-two tests vanishing
on all their projected labels. -/
theorem upper_bound (F : FourCase) (a : RowLabels) (hs : ExteriorSeven)
    (ha : Distinct a F.exterior) (hz : ∀ i ∈ F.active, a i = 0)
    (hb : 8 ≤ countHigh a)
    (hp : ∀ X ∈ tests, onSlots F.C (silent a X) ≤ pure F.u) :
    (∑ X ∈ tests, excess F.C a X) + 6 < 4 * countHigh a := by
  obtain ⟨V, hv, hd, hne⟩ := remove_one F
  let S := fun X => (onSlots F.C (silent a X)).comap V.subtype
  let T := fun y : V => hits (F.C y) \ F.active
  have hin (y : V) : T y ⊆ F.exterior :=
    fun _ hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
  have hlen (y : V) (hy : y ≠ 0) : 7 ≤ (T y).card :=
    hs F y (hv y.property) (fun h => hy (Subtype.ext h)) (fun he => hne (he ▸ y.property))
  have hsum (y z : V) : T (y + z) = (T y \ T z) ∪ (T z \ T y) :=
    support_sum F.C y z F.active
  have hn (y z : V) (h : y ≠ z) : y + z ≠ 0 := by
    intro he
    apply h
    apply Subtype.ext
    funext j k
    have h0 : y.val j k + z.val j k = 0 :=
      congrArg (fun w : V => w.val j k) he
    exact (eq_neg_of_add_eq_zero_left h0).trans (CharTwo.neg_eq _)
  have hmem (y : V) (X : RowBox) : y ∈ S X ↔ T y ⊆ silent a X := by
    change V.subtype y ∈ onSlots F.C (silent a X) ↔ _
    constructor
    · intro hy i hi
      by_contra hnot
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2 (hy i hnot)
    · intro hy i hi
      by_contra hnot
      have hout : i ∉ F.active := by
        intro h
        apply hi
        rw [mem_silent, hz i h]
        simp [rowPair]
      exact hi (hy (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, hout⟩))
  have hm (y : V) : (tests.filter fun X => y ∈ S X) = vanish a (T y) := by
    ext X
    simp only [vanish, Finset.mem_filter, hmem]
  have hle : (∑ X ∈ tests, excess F.C a X) ≤ ∑ X ∈ tests, Module.finrank K (S X) := by
    apply Finset.sum_le_sum
    intro X hX
    exact compare_dim _ _ _ (hp X hX) hv (pure_dim F.hu) hd
  apply lt_of_le_of_lt (Nat.add_le_add_right hle 6)
  refine fano_bound hd tests S (countHigh a) hb ?_ ?_ ?_
  · intro y hy
    rw [hm]
    exact vanish_seven ha (hin y) (le_trans (by decide) (hlen y hy))
  · intro y z hy hz' he
    rw [hm, hm]
    exact pair_high ha (hin y) (hin z) (hsum y z) (hlen y hy) (hlen z hz') (hlen _ (hn y z he))
  · intro y z hy hz' he
    rw [hm, hm, hm]
    intro h₁ h₂
    obtain ⟨hh, hc⟩ := pair_vanish ha (hin y) (hin z) (hsum y z)
      (hlen y hy) (hlen z hz') (hlen _ (hn y z he)) h₁ h₂
    refine ⟨?_, hc⟩
    intro X _ hX
    rw [hmem, hmem]
    exact hh X ((hmem _ _).mp hX)

end Lower28.Pencil
