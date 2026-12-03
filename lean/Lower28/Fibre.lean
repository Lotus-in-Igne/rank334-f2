module
public import Lower28.Basic

@[expose] public section

open scoped BigOperators

namespace Lower28

private theorem binary_cases (a : K) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem exists_one {v : Vec} (hv : v ≠ 0) : ∃ t, v t = 1 := by
  by_contra! h
  apply hv
  funext i
  exact (binary_cases (v i)).resolve_right (h i)

private theorem evalRow_surjective {p : Vec} (hp : p ≠ 0) :
    Function.Surjective (evalRow p) := by
  obtain ⟨t, ht⟩ := exists_one hp
  intro w
  refine ⟨Pi.single t w, ?_⟩
  funext j
  change (∑ i, p i * (Pi.single t w : Rect) i j) = w j
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _) (by
    intro i _ hi
    simp [Pi.single_eq_of_ne hi])]
  simp [ht]

/-- Test against the coordinate differences orthogonal to `v`. -/
private theorem annihilator_coord {v w : Vec} {t : Fin 3} (ht : v t = 1)
    (hw : ∀ x, dotProduct v x = 0 → dotProduct w x = 0) (i : Fin 3) :
    w i = v i * w t := by
  let x : Vec := Pi.single i 1 - Pi.single t (v i)
  have hx : dotProduct v x = 0 := by simp [x, ht]
  rw [mul_comm]
  simpa only [x, dotProduct_sub, dotProduct_single, mul_one, sub_eq_zero] using hw x hx

private theorem response_zero_on_fibre {α : Row} {v x : Vec} {i : Fin 27}
    (hx : dotProduct v x = 0) (hi : i ∈ fibre α v) : response α x i = 0 := by
  rcases (Finset.mem_filter.mp hi).2 with h | h <;> simp [response, h, hx]

private theorem response_separates {α : Row} {v : Vec} {i : Fin 27}
    (hi : i ∉ fibre α v) :
    ∃ x, dotProduct v x = 0 ∧ response α x i ≠ 0 := by
  by_contra! h
  by_cases hv : v = 0
  · have hz : α i = 0 := dotProduct_eq_zero _ (fun x => h x (by simp [hv]))
    exact hi (by simp [fibre, hz])
  obtain ⟨t, ht⟩ := exists_one hv
  have hw := annihilator_coord (w := α i) ht h
  apply hi
  simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases binary_cases (α i t) with h₀ | h₁
  · left
    funext j
    simpa [h₀] using hw j
  · right
    funext j
    simpa [h₁] using hw j

/-- If `B Y` is supported on the fibre, every column of `Y` lies on the line of `v`. -/
theorem fibre_pure {p v : Vec} {α : Row} {B C : Code}
    (hp : p ≠ 0) (hv : v ≠ 0) (h : RowIdentity p α B C) :
    onSlots B (fibre α v) ≤ pure v := by
  intro Y hY
  have hrow (x : Vec) (hx : dotProduct v x = 0) : evalRow x Y = 0 := by
    apply dotProduct_eq_zero
    intro w
    obtain ⟨Z, rfl⟩ := evalRow_surjective hp w
    rw [← h x Y Z]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ fibre α v
    · simp [response_zero_on_fibre hx hi]
    · simp [hY i hi]
  obtain ⟨t, ht⟩ := exists_one hv
  refine ⟨Y t, ?_⟩
  funext i j
  change v i * Y t j = Y i j
  symm
  refine annihilator_coord (w := fun k => Y k j) ht ?_ i
  intro x hx
  rw [dotProduct_comm]
  exact congrFun (hrow x hx) j

private theorem rect_finrank : Module.finrank K Rect = 12 := by
  change Module.finrank K (Fin 3 → Wide) = 12
  rw [Module.finrank_pi_fintype]
  simp [Wide]

/-- If every `Y ∈ U` whose word vanishes on `T` belongs to `W`, then the
dimension of `U` is at most the number of slots in `T` plus the dimension of `W`. -/
theorem dim_le_card_add (L : Code) (T : Slots) (U W : Submodule K Rect)
    (h : ∀ Y ∈ U, (∀ i ∈ T, L Y i = 0) → Y ∈ W) :
    dim U ≤ T.card + dim W := by
  let f : U →ₗ[K] (↥T → K) :=
    (LinearMap.funLeft K K (fun i : ↥T => i.val)).comp (L.comp U.subtype)
  have hker : (LinearMap.ker f).map U.subtype ≤ W := by
    rw [Submodule.map_le_iff_le_comap]
    intro Y hY
    refine h Y.val Y.property ?_
    intro i hi
    exact congrFun (LinearMap.mem_ker.mp hY) ⟨i, hi⟩
  have hk := Submodule.finrank_mono hker
  rw [Submodule.finrank_map_subtype_eq] at hk
  have hr := Submodule.finrank_le (LinearMap.range f)
  rw [Module.finrank_pi, Fintype.card_coe] at hr
  unfold dim
  rw [← f.finrank_range_add_finrank_ker]
  exact Nat.add_le_add hr hk

/-- A minimal set of coordinates detecting `B` outside `I` admits a word
isolating each of its coordinates. -/
private theorem exists_pivots (B : Code) (I : Slots) :
    ∃ T : Slots, T ⊆ Iᶜ ∧
      (∀ Y, (∀ i ∈ T, B Y i = 0) → Y ∈ onSlots B I) ∧
      ∀ i ∈ T, ∃ Y, (∀ j ∈ T.erase i, B Y j = 0) ∧ B Y i ≠ 0 := by
  let detects (T : Slots) := ∀ Y, (∀ i ∈ T, B Y i = 0) → Y ∈ onSlots B I
  have hJ : detects Iᶜ := fun Y hY i hi => hY i (Finset.mem_compl.mpr hi)
  obtain ⟨T, hT, hB, hmin⟩ := exists_minimal_le_of_wellFoundedLT detects Iᶜ hJ
  refine ⟨T, hT, hB, ?_⟩
  intro i hi
  by_contra! h
  have he : detects (T.erase i) := by
    intro Y hY
    apply hB Y
    rw [← Finset.insert_erase hi, Finset.forall_mem_insert]
    exact ⟨h Y hY, hY⟩
  exact Finset.notMem_erase i T (hmin he (Finset.erase_subset i T) hi)

/-- Partition the complement of the fibre into pivots for `B` and the remaining
coordinates. On `plane p`, vanishing of `C Z` on the latter forces vanishing
at each pivot by isolating its term in `RowIdentity`. Rank-nullity on the
two parts gives the constant `27 - 12 - 8 = 7`. -/
theorem fibre_bound_any {p v : Vec} {α : Row} {B C : Code}
    (hp : p ≠ 0) (h : RowIdentity p α B C) :
    (fibre α v).card ≤ 7 + dim (onSlots B (fibre α v)) +
      dim (onSlots C (fibre α v) ⊓ plane p) := by
  let I := fibre α v
  obtain ⟨T, hT, hB, hpivot⟩ := exists_pivots B I
  have hBd := dim_le_card_add B T ⊤ (onSlots B I) (fun Y _ => hB Y)
  have hCd : dim (plane p) ≤ (Iᶜ \ T).card + dim (onSlots C I ⊓ plane p) := by
    apply dim_le_card_add C
    intro Z hZ hrest
    refine ⟨?_, hZ⟩
    intro i hi
    by_cases hit : i ∈ T
    · obtain ⟨Y, hY, hYi⟩ := hpivot i hit
      obtain ⟨x, hx, hxi⟩ := response_separates hi
      have hsum : (∑ j, response α x j * B Y j * C Z j) =
          response α x i * B Y i * C Z i := by
        apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        intro j _ hji
        by_cases hj : j ∈ I
        · simp [response_zero_on_fibre hx hj]
        by_cases hjt : j ∈ T
        · simp [hY j (Finset.mem_erase.mpr ⟨hji, hjt⟩)]
        · simp [hrest j (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hj, hjt⟩)]
      have hzero : response α x i * B Y i * C Z i = 0 := by
        rw [← hsum, h x Y Z, show evalRow p Z = 0 from hZ, dotProduct_zero]
      exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero hxi hYi)
    · exact hrest i (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hi, hit⟩)
  have htop : dim (⊤ : Submodule K Rect) = 12 := by
    rw [dim, finrank_top, rect_finrank]
  have hplane := (evalRow p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (evalRow_surjective hp), finrank_top,
    show Module.finrank K Wide = 4 from Module.finrank_fin_fun K, rect_finrank] at hplane
  change 4 + dim (plane p) = 12 at hplane
  have hsplit := Finset.card_sdiff_add_card_eq_card hT
  have htotal : I.card + (Iᶜ).card = 27 := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  change I.card ≤ 7 + dim (onSlots B I) + dim (onSlots C I ⊓ plane p)
  omega

theorem fibre_bound {p v : Vec} {α : Row} {B C : Code}
    (hp : p ≠ 0) (_hv : v ≠ 0) (h : RowIdentity p α B C) :
    (fibre α v).card ≤ 7 + dim (onSlots B (fibre α v)) +
      dim (onSlots C (fibre α v) ⊓ plane p) := fibre_bound_any hp h

end Lower28
