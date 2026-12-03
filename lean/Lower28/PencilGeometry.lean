module
public import Lower28.Pencil

@[expose] public section
open scoped BigOperators Matrix

namespace Lower28.Pencil

/-- Exterior sites are distinguished by their nonzero two-row labels. -/
structure Distinct (a : RowLabels) (E : Slots) : Prop where
  ne : ∀ i ∈ E, a i ≠ 0
  inj : Set.InjOn a (↑E : Set (Fin 27))

def vanish (a : RowLabels) (T : Slots) : Finset RowBox :=
  tests.filter (fun X => T ⊆ silent a X)

def labelSpan (a : RowLabels) (T : Slots) : Submodule K RowBox :=
  Submodule.span K (↑(T.image a) : Set RowBox)

variable {a : RowLabels} {E S T : Slots}

theorem mem_vanish {X : RowBox} : X ∈ vanish a T ↔ X ∈ tests ∧ T ⊆ silent a X :=
  Finset.mem_filter

theorem mem_silent {X : RowBox} {i : Fin 27} : i ∈ silent a X ↔ rowPair (a i) X = 0 := by
  simp [silent, live, hits]

theorem silence_iff {X : RowBox} :
    T ⊆ silent a X ↔ ∀ b ∈ labelSpan a T, rowPair X b = 0 := by
  have he (i : Fin 27) : rowPair X (a i) = rowPair (a i) X := by
    simp [rowPair, mul_comm]
  constructor
  · intro h
    change labelSpan a T ≤ LinearMap.ker (rowPair X)
    apply Submodule.span_le.mpr
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    exact (he i).trans (mem_silent.mp (h hi))
  · intro h i hi
    rw [mem_silent, ← he]
    exact h _ (Submodule.subset_span (Finset.mem_image_of_mem a hi))

private theorem rowPair_inj : Function.Injective rowPair := by
  intro X Y he
  funext i j
  have h := DFunLike.congr_fun he (Matrix.single i j 1)
  have hs (a : RowBox) : rowPair a (Matrix.single i j 1) = a i j := by
    change (∑ r, ∑ t, a r t * Matrix.single i j 1 r t) = _
    simp [Matrix.single_apply, mul_ite, ite_and]
  exact (hs X).symm.trans (h.trans (hs Y))

/-- Count incidences in the dual of the six-dimensional input. -/
private theorem orth_card (a : RowLabels) (T : Slots) (R : Finset RowBox)
    (hr : ∀ X ∈ R, T ⊆ silent a X) :
    R.card ≤ 2 ^ (6 - Module.finrank K (labelSpan a T)) := by
  classical
  let U := labelSpan a T
  let D := U.dualAnnihilator
  have hmem (X : RowBox) (hx : X ∈ R) : rowPair X ∈ D := by
    apply (U.mem_dualAnnihilator _).mpr
    exact silence_iff.mp (hr X hx)
  let f : ↥R → D := fun X => ⟨rowPair X.val, hmem X.val X.property⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (rowPair_inj (congrArg Subtype.val h))
  letI : Fintype D := Fintype.ofEquiv _ (Module.finBasis K D).equivFun.symm.toEquiv
  have bound := Fintype.card_le_of_injective f hf
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  rw [finrank_rowBox] at hdim
  have hd : Module.finrank K D = 6 - Module.finrank K U := by unfold D; omega
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := K) (V := D), ZMod.card, hd] at bound
  exact bound

private theorem zero_or_vanish (a : RowLabels) (T : Slots)
    (X : RowBox) (hx : X ∈ insert 0 (vanish a T)) : T ⊆ silent a X := by
  rcases Finset.mem_insert.mp hx with rfl | h
  · intro i _
    rw [mem_silent, map_zero]
  exact (mem_vanish.mp h).2

theorem vanish_card (a : RowLabels) (T : Slots) :
    (vanish a T).card + 1 ≤ 2 ^ (6 - Module.finrank K (labelSpan a T)) := by
  have h0 : (0 : RowBox) ∉ vanish a T := by simp [vanish, tests, high]
  simpa [h0] using orth_card a T _ (zero_or_vanish a T)

theorem label_card (ha : Distinct a E) (ht : T ⊆ E) :
    T.card + 1 ≤ 2 ^ Module.finrank K (labelSpan a T) := by
  classical
  let U := labelSpan a T
  letI : Fintype U := Fintype.ofFinite U
  have h0 : 0 ∉ T.image a := by
    intro h
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
    exact ha.ne i (ht hi) he
  let R := insert (0 : RowBox) (T.image a)
  have hsub : (↑R : Set RowBox) ⊆ U := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | h
    · exact U.zero_mem
    · exact Submodule.subset_span h
  let f : ↥R → U := fun x => ⟨x, hsub x.property⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun b : U => b.val) h)
  have bound := Fintype.card_le_of_injective f hf
  have hi : Set.InjOn a (↑T : Set (Fin 27)) := ha.inj.mono (by exact_mod_cast ht)
  rw [Fintype.card_coe, Module.card_eq_pow_finrank (K := K) (V := U), ZMod.card] at bound
  simpa [R, h0, Finset.card_image_of_injOn hi] using bound

private theorem at_least_three (ha : Distinct a E) (ht : T ⊆ E) (h : 4 ≤ T.card) :
    3 ≤ Module.finrank K (labelSpan a T) := by
  by_contra! hn
  have bound := (label_card ha ht).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show _ ≤ 2 by exact Nat.le_of_lt_succ hn))
  omega

theorem vanish_seven (ha : Distinct a E) (ht : T ⊆ E) (h : 4 ≤ T.card) :
    (vanish a T).card ≤ 7 := by
  have hd := at_least_three ha ht h
  have bound := (vanish_card a T).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 - Module.finrank K (labelSpan a T) ≤ 3 by omega))
  omega

theorem frequent (ha : Distinct a E) (ht : T ⊆ E) (h : 7 ≤ T.card)
    (hv : 4 ≤ (vanish a T).card) :
    T.card = 7 ∧ Module.finrank K (labelSpan a T) = 3 := by
  have hd := at_least_three ha ht (by omega)
  have he : Module.finrank K (labelSpan a T) ≤ 3 := by
    by_contra! hn
    have bound := (vanish_card a T).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 6 - Module.finrank K (labelSpan a T) ≤ 2 by omega))
    omega
  have hc := (label_card ha ht).trans (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  omega

theorem frequent_subset (ha : Distinct a E) (ht : T ⊆ E) (h : 7 ≤ T.card)
    (hv : 4 ≤ (vanish a T).card) (hs : S ⊆ T) (hn : 4 ≤ S.card)
    {X : RowBox} (hx : S ⊆ silent a X) : T ⊆ silent a X := by
  have hd := (frequent ha ht h hv).2
  have he := at_least_three ha (hs.trans ht) hn
  have hl : labelSpan a S ≤ labelSpan a T :=
    Submodule.span_mono (by exact_mod_cast Finset.image_subset_image hs)
  have eq := Submodule.eq_of_le_of_finrank_le hl (by omega)
  rw [silence_iff, ← eq]
  exact silence_iff.mp hx

/-- In the equality case each of the three row projections is onto. -/
private theorem surjects (ha : Distinct a E) (ht : T ⊆ E) (h : 7 ≤ T.card)
    (hv : (vanish a T).card = 7) (f : RowBox →ₗ[K] Vec)
    (hf : ∀ X, high X → f X ≠ 0) (z : Vec) :
    ∃ X, T ⊆ silent a X ∧ f X = z := by
  let R := insert (0 : RowBox) (vanish a T)
  have hz : (0 : RowBox) ∉ vanish a T := by simp [vanish, tests, high]
  have hr : R.card = 8 := by rw [Finset.card_insert_of_notMem hz, hv]
  have he : Set.InjOn f (↑R : Set RowBox) := by
    intro X hX Y hY eq
    have hd : T ⊆ silent a (X - Y) := by
      intro i hi
      rw [mem_silent, map_sub, mem_silent.mp (zero_or_vanish a T X hX hi),
        mem_silent.mp (zero_or_vanish a T Y hY hi), sub_zero]
    have hx : X - Y ∈ R := by
      by_contra hn
      have hb := orth_card a T (insert (X - Y) R) (by
        intro Z hm
        rcases Finset.mem_insert.mp hm with rfl | hh
        · exact hd
        · exact zero_or_vanish a T _ hh)
      rw [Finset.card_insert_of_notMem hn, hr, (frequent ha ht h (by omega)).2] at hb
      contradiction
    rcases Finset.mem_insert.mp hx with hh | hh
    · exact sub_eq_zero.mp hh
    exact False.elim (hf _ (Finset.mem_filter.mp (mem_vanish.mp hh).1).2
      (by rw [map_sub, eq, sub_self]))
  have hall : R.image f = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn he, hr]; simp [Vec, K])
  obtain ⟨X, hx, he⟩ := Finset.mem_image.mp (show z ∈ R.image f by rw [hall]; simp)
  exact ⟨X, zero_or_vanish a T _ hx, he⟩

theorem all_high (ha : Distinct a E) (ht : T ⊆ E) (h : 7 ≤ T.card)
    (hv : (vanish a T).card = 7) {i : Fin 27} (hi : i ∈ T) : high (a i) := by
  let p : Fin 2 → RowBox →ₗ[K] Vec := fun j => LinearMap.proj j
  have n := ha.ne i (ht hi)
  have pair (X : RowBox) (hx : T ⊆ silent a X) :
      dotProduct (a i 0) (X 0) + dotProduct (a i 1) (X 1) = 0 := by
    have hc := mem_silent.mp (hx hi)
    change (∑ r, ∑ t, a i r t * X r t) = 0 at hc
    rw [Fin.sum_univ_two] at hc
    exact hc
  have ne (h₀ : a i 0 = 0) (h₁ : a i 1 = 0) : False :=
    n (by funext k; fin_cases k; exact h₀; exact h₁)
  refine ⟨?_, ?_, ?_⟩
  · intro h₀
    apply ne h₀
    apply dotProduct_eq_zero
    intro z
    obtain ⟨X, hx, rfl⟩ := surjects ha ht h hv (p 1) (fun _ hX => hX.2.1) z
    simpa only [h₀, zero_dotProduct, zero_add] using pair X hx
  · intro h₁
    apply ne _ h₁
    apply dotProduct_eq_zero
    intro z
    obtain ⟨X, hx, rfl⟩ := surjects ha ht h hv (p 0) (fun _ hX => hX.1) z
    simpa only [h₁, zero_dotProduct, add_zero] using pair X hx
  · intro he
    have h₀ : a i 0 = 0 := by
      apply dotProduct_eq_zero
      intro z
      obtain ⟨X, hx, rfl⟩ := surjects ha ht h hv (p 0 - p 1) (fun _ hX =>
        sub_ne_zero.mpr hX.2.2) z
      change dotProduct (a i 0) (X 0 - X 1) = 0
      rw [dotProduct_sub, show ∀ a b : K, a - b = a + b by decide]
      simpa only [he] using pair X hx
    exact ne h₀ (he.symm.trans h₀)

private theorem differences {U : Slots} (ha : Distinct a E)
    (ht : T ⊆ E) (hs : S ⊆ E) (he : U = (T \ S) ∪ (S \ T))
    (ht7 : 7 ≤ T.card) (hs7 : 7 ≤ S.card) (hu7 : 7 ≤ U.card)
    (htv : 4 ≤ (vanish a T).card) (hsv : 4 ≤ (vanish a S).card) :
    T.card = 7 ∧ S.card = 7 ∧ 4 ≤ (T \ S).card ∧ 4 ≤ (S \ T).card ∧ 8 ≤ U.card := by
  have ht' := (frequent ha ht ht7 htv).1
  have hs' := (frequent ha hs hs7 hsv).1
  have h₁ := Finset.card_sdiff_add_card_inter T S
  have h₂ := Finset.card_sdiff_add_card_inter S T
  rw [Finset.inter_comm] at h₂
  have hd : Disjoint (T \ S) (S \ T) := by
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have h₃ : U.card = (T \ S).card + (S \ T).card := he ▸ Finset.card_union_of_disjoint hd
  omega

/-- Two frequent directions both vanish wherever their sum vanishes. The
support of that sum has even size, at least eight, so it is infrequent. -/
theorem pair_vanish {U : Slots} (ha : Distinct a E)
    (ht : T ⊆ E) (hs : S ⊆ E) (he : U = (T \ S) ∪ (S \ T))
    (ht7 : 7 ≤ T.card) (hs7 : 7 ≤ S.card) (hu7 : 7 ≤ U.card)
    (htv : 4 ≤ (vanish a T).card) (hsv : 4 ≤ (vanish a S).card) :
    (∀ X, U ⊆ silent a X → T ⊆ silent a X ∧ S ⊆ silent a X) ∧ (vanish a U).card ≤ 3 := by
  obtain ⟨_, _, h₁, h₂, h₃⟩ := differences ha ht hs he ht7 hs7 hu7 htv hsv
  have h₄ : T \ S ⊆ U := he ▸ Finset.subset_union_left
  have h₅ : S \ T ⊆ U := he ▸ Finset.subset_union_right
  have hu : U ⊆ E := he ▸ Finset.union_subset (Finset.sdiff_subset.trans ht) (Finset.sdiff_subset.trans hs)
  refine ⟨fun _ hx => ⟨frequent_subset ha ht ht7 htv Finset.sdiff_subset h₁ (h₄.trans hx),
    frequent_subset ha hs hs7 hsv Finset.sdiff_subset h₂ (h₅.trans hx)⟩, ?_⟩
  by_contra! hv
  have := (frequent ha hu hu7 hv).1
  omega

theorem pair_high {U : Slots} (ha : Distinct a E)
    (ht : T ⊆ E) (hs : S ⊆ E) (he : U = (T \ S) ∪ (S \ T))
    (ht7 : 7 ≤ T.card) (hs7 : 7 ≤ S.card) (hu7 : 7 ≤ U.card)
    (htv : (vanish a T).card = 7) (hsv : (vanish a S).card = 7) :
    9 ≤ countHigh a := by
  obtain ⟨ht', hs', h₁, _, _⟩ :=
    differences ha ht hs he ht7 hs7 hu7 (by omega) (by omega)
  have hlo : (T ∪ S).card ≤ countHigh a := by
    apply Finset.card_le_card
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hi with h | h
    · exact all_high ha ht ht7 htv h
    · exact all_high ha hs hs7 hsv h
  have h₂ := Finset.card_sdiff_add_card_inter T S
  have h₃ := Finset.card_union_add_card_inter T S
  omega

end Lower28.Pencil
