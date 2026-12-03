module
public import Lower28.Light
public import Lower28.Silent

@[expose] public section

open scoped BigOperators

namespace Lower28

/-- The binary weight sum on ten slots rules out eight or more words
when every nonzero word has weight at least six. -/
theorem capacity6_ten (L : Code) (I : Slots) (h6 : distance6 L) (hi : I.card ≤ 10) :
    dim (onSlots L I) ≤ 2 := by
  classical
  let U := onSlots L I
  letI : Fintype U := Fintype.ofFinite U
  have hcard : Fintype.card U = 2 ^ dim U := by
    rw [dim, Module.card_fintype (Module.finBasis K U), Fintype.card_fin, ZMod.card]
  let S := (Finset.univ : Finset U).erase 0
  have hmin : ∀ X ∈ S, 6 ≤ wt (L (X : Rect)) := by
    intro X hX
    exact h6 X (by simpa [S] using hX)
  have hlow := Finset.sum_le_sum hmin
  have hsum : (∑ X ∈ S, wt (L (X : Rect))) = ∑ X : U, wt (L (X : Rect)) :=
    Finset.sum_erase _ (by simp [wt, hits])
  rw [hsum, show (∑ _ ∈ S, 6) = (Fintype.card U - 1) * 6 by simp [S]] at hlow
  obtain ⟨a, ha, htotal⟩ := weight_total L U I le_rfl
  have hhigh := Nat.mul_le_mul_right (Fintype.card U) (ha.trans hi)
  change dim U ≤ 2
  by_contra! hd
  have hmany : 8 ≤ 2 ^ dim U := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ dim U by omega)
  omega

/-- Shortening a silent fibre to ten slots would preserve at least three dimensions. -/
theorem silent_nine {p : Vec} {α : Row} {B C : Code}
    (hp : p ≠ 0) (ht : RowIdentity p α B C) (h6 : distance6 C) :
    (fibre α 0).card ≤ 9 := by
  let I := fibre α 0
  have hdim := fibre_bound_any (v := 0) hp ht
  rw [onSlots_silent hp ht, show dim (⊥ : Submodule K Rect) = 0 from finrank_bot K Rect,
    add_zero] at hdim
  change I.card ≤ 7 + dim (onSlots C I ⊓ plane p) at hdim
  change I.card ≤ 9
  by_contra! hn
  obtain ⟨J, hJI, hj⟩ := Finset.exists_subset_card_eq (show 10 ≤ I.card by omega)
  have hshort := dim_le_card_add C (I \ J) (onSlots C I ⊓ plane p) (onSlots C J) (by
    intro Y hY hz i hi
    by_cases hm : i ∈ I
    · exact hz i (Finset.mem_sdiff.mpr ⟨hm, hi⟩)
    · exact hY.1 i hm)
  have hsplit := Finset.card_sdiff_add_card_eq_card hJI
  have hcap := capacity6_ten C J h6 hj.le
  omega

private lemma wt_sub_union (a b : Word) :
    wt (a - b) + (hits a ∩ hits b).card = (hits a ∪ hits b).card := by
  have he : hits (a - b) = (hits a ∪ hits b) \ (hits a ∩ hits b) := by
    ext i
    simp only [hits, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
      Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    exact (show ∀ x y : K, x - y ≠ 0 ↔ (x ≠ 0 ∨ y ≠ 0) ∧ ¬ (x ≠ 0 ∧ y ≠ 0) by decide) _ _
  rw [wt, he, Finset.card_sdiff_add_card_eq_card
    (Finset.inter_subset_left.trans Finset.subset_union_left)]

/-- Two distinct light words on a silent fibre must both weigh six
and share exactly three slots. -/
theorem plane_few {p : Vec} {α : Row} {B C : Code}
    (hp : p ≠ 0) (ht : RowIdentity p α B C) (h6 : distance6 C)
    (hl : ∀ Z ∈ plane p, Z ≠ 0 → wt (C Z) < 8 → Z ∈ onSlots C (fibre α 0))
    (ho : ∀ Z W : Rect, wt (C Z) = 6 → wt (C W) = 6 →
      3 ≤ (hits (C Z) ∩ hits (C W)).card → Z = W) : planeFew C p := by
  have hsub (Z : Rect) (hZ : Z ∈ onSlots C (fibre α 0)) : hits (C Z) ⊆ fibre α 0 := by
    intro i hi
    by_contra hn
    exact (Finset.mem_filter.mp hi).2 (hZ i hn)
  intro Z hZ hnZ hwZ W hW hnW hwW
  by_contra hne
  have hu := Finset.union_subset (hsub Z (hl Z hZ hnZ hwZ)) (hsub W (hl W hW hnW hwW))
  have hlen := (Finset.card_le_card hu).trans (silent_nine hp ht h6)
  have hz := h6 Z hnZ
  have hw := h6 W hnW
  have hd := h6 (Z - W) (sub_ne_zero.mpr hne)
  rw [map_sub] at hd
  have hdiff := wt_sub_union (C Z) (C W)
  have hsum := Finset.card_union_add_card_inter (hits (C Z)) (hits (C W))
  change _ + _ = wt (C Z) + wt (C W) at hsum
  exact hne (ho Z W (by omega) (by omega) (by omega))

/-- At most two coordinates can vanish on all rectangles with rows
orthogonal to a fixed nonzero width vector. -/
def widthLineCap2 (B : Code) : Prop :=
  ∀ v : Wide, v ≠ 0 → ∀ I : Slots,
    (∀ Y : Rect, (∀ i, dotProduct v (Y i) = 0) → Y ∈ onSlots B Iᶜ) → I.card ≤ 2

private def rowSpace (v w : Wide) : Submodule K Wide :=
  LinearMap.ker (dotProductBilin K K v) ⊓ LinearMap.ker (dotProductBilin K K w)

private lemma widthPlane_rows (v w : Wide) (Y : Rect) :
    Y ∈ widthPlane v w ↔ ∀ i, Y i ∈ rowSpace v w := by
  rw [mem_widthPlane]
  change _ ↔ ∀ i, dotProduct v (Y i) = 0 ∧ dotProduct w (Y i) = 0
  simp only [dotProduct_comm]

private lemma rowSpace_rank (v w : Wide) : 2 ≤ Module.finrank K (rowSpace v w) := by
  let f : Wide →ₗ[K] K × K := (dotProductBilin K K v).prod (dotProductBilin K K w)
  have h := f.finrank_range_add_finrank_ker
  have hk : LinearMap.ker f = rowSpace v w := LinearMap.ker_prod _ _
  rw [hk, show Module.finrank K Wide = 4 by simp [Wide]] at h
  have hle := (LinearMap.range f).finrank_le
  rw [Module.finrank_prod, Module.finrank_self] at hle
  omega

private lemma contains_hyperplane (S : Submodule K Wide) (hs : 3 ≤ Module.finrank K S) :
    ∃ v : Wide, v ≠ 0 ∧ ∀ x : Wide, dotProduct v x = 0 → x ∈ S := by
  by_cases htop : S = ⊤
  · exact ⟨Pi.single 0 1, by simp, by simp [htop]⟩
  obtain ⟨f, hf, hle⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr htop)
  have hr := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  rw [show Module.finrank K Wide = 4 by simp [Wide]] at hr
  have he : S = LinearMap.ker f := Submodule.eq_of_le_of_finrank_le hle (by omega)
  let v : Wide := fun i => f (fun j => if i = j then 1 else 0)
  have hpair (x : Wide) : f x = dotProduct v x := by
    rw [dotProduct_comm]
    exact LinearMap.pi_apply_eq_sum_univ f x
  have hv : v ≠ 0 := by
    intro h
    apply hf
    apply LinearMap.ext
    intro x
    simp [hpair, h]
  refine ⟨v, hv, fun x hx => ?_⟩
  rw [he, LinearMap.mem_ker, hpair, hx]

/-- Distinct width planes span all rectangles on some row hyperplane.
Their common silent coordinates therefore obey the width-line cap. -/
theorem width_intersection {B : Code} (hline : widthLineCap2 B)
    {a b c d : Wide} {I J : Slots} (hI : widthPlane a b ≤ onSlots B Iᶜ)
    (hJ : widthPlane c d ≤ onSlots B Jᶜ) (hne : widthPlane a b ≠ widthPlane c d) :
    (I ∩ J).card ≤ 2 := by
  let S := rowSpace a b ⊔ rowSpace c d
  have hs : 3 ≤ Module.finrank K S := by
    by_contra! hn
    have h1 := rowSpace_rank a b
    have h2 := rowSpace_rank c d
    have e1 : rowSpace a b = S := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
    have e2 : rowSpace c d = S := Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
    apply hne
    ext Y
    rw [widthPlane_rows, widthPlane_rows, e1, e2]
  obtain ⟨v, hv, hrow⟩ := contains_hyperplane S hs
  apply hline v hv
  intro Y hY
  choose X hX Z hZ he using fun r => Submodule.mem_sup.mp (hrow (Y r) (hY r))
  have hXI := hI ((widthPlane_rows a b X).mpr hX)
  have hZJ := hJ ((widthPlane_rows c d Z).mpr hZ)
  intro i hi
  obtain ⟨hiI, hiJ⟩ := Finset.mem_inter.mp (Finset.notMem_compl.mp hi)
  rw [← show X + Z = Y from funext he, map_add, Pi.add_apply,
    hXI i (Finset.notMem_compl.mpr hiI), hZJ i (Finset.notMem_compl.mpr hiJ), add_zero]

/-- Three shared slots force the same width plane. Its six-slot cap then
forces the two weight-six words to agree. -/
theorem overlap {A : Labels} {B C : Code} (ht : Identities A B C)
    (hSix : planeSix B) (hLine : widthLineCap2 B) (hPure : pureEight C)
    (Z W : Rect) (hz : wt (C Z) = 6) (hw : wt (C W) = 6)
    (hinter : 3 ≤ (hits (C Z) ∩ hits (C W)).card) : Z = W := by
  have nonpure (Y : Rect) (hy : wt (C Y) = 6) : ∀ u : Vec, Y ∉ pure u := by
    intro u hu
    have hn : Y ≠ 0 := by rintro rfl; simp [wt, hits] at hy
    have := hPure u Y hu hn
    omega
  obtain ⟨a, b, hab, hZ⟩ := tight_width ht (nonpure Z hz) hz
  obtain ⟨c, d, _, hW⟩ := tight_width ht (nonpure W hw) hw
  have he : widthPlane a b = widthPlane c d := by
    by_contra hn
    have := width_intersection hLine hZ hW hn
    omega
  have hu : (hits (C Z) ∪ hits (C W)).card ≤ 6 := by
    apply hSix a b hab
    intro Y hY i hi
    rcases Finset.mem_union.mp (Finset.notMem_compl.mp hi) with h | h
    · exact hZ hY i (Finset.notMem_compl.mpr h)
    · exact hW (he ▸ hY) i (Finset.notMem_compl.mpr h)
  by_contra hn
  have hlo := distance6_of_pureEight ht hPure (Z - W) (sub_ne_zero.mpr hn)
  rw [map_sub] at hlo
  have hdiff := wt_sub_union (C Z) (C W)
  omega

end Lower28
