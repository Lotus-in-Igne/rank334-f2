module
public import Lower28.Minors
public import Lower28.Fibre

@[expose] public section

open scoped BigOperators

namespace Lower28

/-- Minimal coordinates detecting the exterior of each word on T. Each pivot
can be isolated by an output test in T. -/
private theorem exterior_pivots (C : Code) (I : Slots) (T : Submodule K Rect) :
    ∃ P : Slots, P ⊆ Iᶜ ∧ dim T ≤ P.card + dim (onSlots C I ⊓ T) ∧
      ∀ i ∈ P, ∃ Z ∈ T, C Z i = 1 ∧ ∀ j ∈ P, j ≠ i → C Z j = 0 := by
  let detects (P : Slots) := ∀ Z ∈ T, (∀ i ∈ P, C Z i = 0) → Z ∈ onSlots C I
  have hext : detects Iᶜ := fun Z _ h i hi => h i (Finset.mem_compl.mpr hi)
  obtain ⟨P, hP, hdet, hmin⟩ := exists_minimal_le_of_wellFoundedLT detects Iᶜ hext
  refine ⟨P, hP, dim_le_card_add C P T _ (fun Z hZ h => ⟨hdet Z hZ h, hZ⟩), ?_⟩
  intro i hi
  have he : ¬ detects (P.erase i) :=
    fun h => Finset.notMem_erase i P (hmin h (Finset.erase_subset i P) hi)
  unfold detects at he
  push Not at he
  obtain ⟨Z, hZ, hz, hn⟩ := he
  have hi0 : C Z i ≠ 0 := by
    intro e
    apply hn
    apply hdet Z hZ
    rw [← Finset.insert_erase hi, Finset.forall_mem_insert]
    exact ⟨e, hz⟩
  exact ⟨Z, hZ, (show ∀ b : K, b ≠ 0 → b = 1 by decide) _ hi0,
    fun j hj hji => hz j (Finset.mem_erase.mpr ⟨hji, hj⟩)⟩

/-- Transfer the coefficients of all original products to the surviving
slots. The transfer is linear in the output test. -/
private theorem minor_of_product_span {A : Labels} {B C : Code}
    {J : Slots} {U : Submodule K Square} {V : Submodule K Rect}
    (hm : Minor A B C Finset.univ U V)
    (hspan : ∀ i, ∃ c : Word, ∀ X ∈ U, ∀ Y ∈ V,
      squarePair (A i) X * B Y i = ∑ j ∈ J, c j * squarePair (A j) X * B Y j) :
    ∃ C' : Code, Minor A B C' J U V := by
  choose c hc using hspan
  let C' : Code :=
    { toFun := fun Z j => ∑ i, c i j * C Z i
      map_add' := by intro Z W; ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro a Z; ext j; simp [Finset.mul_sum, mul_left_comm] }
  refine ⟨C', ?_⟩
  intro X hX Y hY Z
  change (∑ j ∈ J, squarePair (A j) X * B Y j * (∑ i, c i j * C Z i)) = tensor X Y Z
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← hm X hX Y hY Z]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc i X hX Y hY, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Kill the products on I and use output relations from T to eliminate
exterior pivots. Every restricted product is spanned by the survivors. -/
theorem substitute_minor_span {A : Labels} {B C : Code}
    {U : Submodule K Square} {V : Submodule K Rect} (hm : Minor A B C Finset.univ U V)
    (I : Slots) (T : Submodule K Rect)
    (hkill : U ≤ aCut A I ∨ V ≤ onSlots B Iᶜ)
    (hz : ∀ X ∈ U, ∀ Y ∈ V, ∀ Z ∈ T, tensor X Y Z = 0) :
    ∃ J : Slots, ∃ C' : Code, Minor A B C' J U V ∧
      J.card + I.card + dim T ≤ 27 + dim (onSlots C I ⊓ T) ∧
      ∀ i, ∃ c : Word, ∀ X ∈ U, ∀ Y ∈ V,
        squarePair (A i) X * B Y i = ∑ j ∈ J, c j * squarePair (A j) X * B Y j := by
  obtain ⟨P, hP, hdim, hpivot⟩ := exterior_pivots C I T
  let J := Iᶜ \ P
  have killed {i : Fin 27} (hi : i ∈ I) {X : Square} (hX : X ∈ U) {Y : Rect} (hY : Y ∈ V) :
      squarePair (A i) X * B Y i = 0 := by
    rcases hkill with h | h
    · exact mul_eq_zero_of_left (h hX i hi) _
    · exact mul_eq_zero_of_right _ (h hY i (by simpa using hi))
  have hspan : ∀ i, ∃ c : Word, ∀ X ∈ U, ∀ Y ∈ V,
      squarePair (A i) X * B Y i = ∑ j ∈ J, c j * squarePair (A j) X * B Y j := by
    intro i
    by_cases hi : i ∈ I
    · refine ⟨0, ?_⟩
      intro X hX Y hY
      simp [killed hi hX hY]
    by_cases hip : i ∈ P
    · obtain ⟨Z, hZ, hzi, hrest⟩ := hpivot i hip
      refine ⟨C Z, ?_⟩
      intro X hX Y hY
      let g := fun j => squarePair (A j) X * B Y j * C Z j
      have hsum : ∑ j ∈ insert i J, g j = 0 := by
        calc
          _ = ∑ j, g j := by
            apply Finset.sum_subset (Finset.subset_univ _)
            intro j _ hj
            by_cases hjI : j ∈ I
            · simp [g, killed hjI hX hY]
            have hji : j ≠ i := fun e => hj (Finset.mem_insert.mpr (Or.inl e))
            have hjP : j ∈ P := by
              by_contra h
              exact hj (Finset.mem_insert_of_mem
                (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hjI, h⟩))
            simp [g, hrest j hjP hji]
          _ = tensor X Y Z := hm X hX Y hY Z
          _ = 0 := hz X hX Y hY Z hZ
      have hiJ : i ∉ J := fun h => (Finset.mem_sdiff.mp h).2 hip
      rw [Finset.sum_insert hiJ] at hsum
      have he := (eq_neg_of_add_eq_zero_left hsum).trans (CharTwo.neg_eq _)
      simpa only [g, hzi, one_mul, mul_one, mul_comm, mul_left_comm, mul_assoc] using he
    · have hiJ : i ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hi, hip⟩
      refine ⟨fun j => if j = i then 1 else 0, ?_⟩
      intro X _ Y _
      simp [ite_mul, hiJ]
  obtain ⟨C', hminor⟩ := minor_of_product_span hm hspan
  refine ⟨J, C', hminor, ?_, hspan⟩
  have hsplit : J.card + P.card = Iᶜ.card := Finset.card_sdiff_add_card_eq_card hP
  have htotal : I.card + Iᶜ.card = 27 := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  omega

theorem substitute_span {A : Labels} {B C : Code} (ht : Identities A B C)
    (I : Slots) (U : Submodule K Square) (V T : Submodule K Rect)
    (hkill : U ≤ aCut A I ∨ V ≤ onSlots B Iᶜ)
    (hz : ∀ X ∈ U, ∀ Y ∈ V, ∀ Z ∈ T, tensor X Y Z = 0) :
    ∃ J : Slots, ∃ C' : Code, Minor A B C' J U V ∧
      J.card + I.card + dim T ≤ 27 + dim (onSlots C I ⊓ T) ∧
      ∀ i, ∃ c : Word, ∀ X ∈ U, ∀ Y ∈ V,
        squarePair (A i) X * B Y i = ∑ j ∈ J, c j * squarePair (A j) X * B Y j :=
  substitute_minor_span (fun X _ Y _ Z => minor_of_identities ht X Submodule.mem_top Y Submodule.mem_top Z)
    I T hkill hz

theorem substitute {A : Labels} {B C : Code} (ht : Identities A B C)
    (I : Slots) (U : Submodule K Square) (V T : Submodule K Rect)
    (hkill : U ≤ aCut A I ∨ V ≤ onSlots B Iᶜ)
    (hz : ∀ X ∈ U, ∀ Y ∈ V, ∀ Z ∈ T, tensor X Y Z = 0) :
    ∃ J : Slots, ∃ C' : Code, Minor A B C' J U V ∧
      J.card + I.card + dim T ≤ 27 + dim (onSlots C I ⊓ T) := by
  obtain ⟨J, C', hminor, hsize, _⟩ := substitute_span ht I U V T hkill hz
  exact ⟨J, C', hminor, hsize⟩

end Lower28
