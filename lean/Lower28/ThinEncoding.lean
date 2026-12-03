module
public import Lower28.ThinMasks

@[expose] public section

open scoped BigOperators

namespace Lower28

/-- Read the six entries in row-major order, starting with the low bit. -/
private def packThin (b : Thin) : ℕ :=
  (b 0 0).val + 2 * (b 0 1).val + 4 * (b 1 0).val + 8 * (b 1 1).val +
    16 * (b 2 0).val + 32 * (b 2 1).val

theorem thinOf_bijective : Function.Bijective thinOf := by
  have he : ∀ x : Six, packThin (thinOf x) = x.val := by decide +kernel
  apply (Fintype.bijective_iff_injective_and_card thinOf).mpr
  constructor
  · intro x y h
    apply Fin.ext
    rw [← he x, ← he y, h]
  · simp [Six, Thin, TwoRect, K]

theorem thinOf_zero : thinOf 0 = 0 := by decide +kernel

theorem highMask_iff (x : Six) : mark highMask x ↔ high (thinOf x) := by
  revert x
  decide +kernel

/-- Over the binary field a rank-deficient pair of columns contains a
zero column or has equal columns. -/
private theorem low_factor (x : Six) :
    ¬ mark highMask x ↔ ∃ d : Vec, ∃ v : Bit2, thinOf x = fun i j => d i * v j := by
  have shape : ∀ z : Six, ¬ mark highMask z ↔
      (∀ i, thinOf z i 0 = 0) ∨ (∀ i, thinOf z i 1 = 0) ∨
        (∀ i, thinOf z i 0 = thinOf z i 1) := by decide +kernel
  rw [shape x]
  constructor
  · rintro (h | h | h)
    · refine ⟨fun i => thinOf x i 1, ![0, 1], ?_⟩
      funext i j
      fin_cases j <;> simp [h]
    · refine ⟨fun i => thinOf x i 0, ![1, 0], ?_⟩
      funext i j
      fin_cases j <;> simp [h]
    · refine ⟨fun i => thinOf x i 0, ![1, 1], ?_⟩
      funext i j
      fin_cases j <;> simp [h]
  · rintro ⟨d, v, he⟩
    rw [he]
    rcases (show ∀ a b : K, a = 0 ∨ b = 0 ∨ a = b by decide) (v 0) (v 1) with h | h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inr (Or.inr (by simp [h]))

/-- Entry of the two-by-two matrix Lᵀ b. -/
private def entry (L b : Thin) (j k : Fin 2) : K :=
  L 0 j * b 0 k + L 1 j * b 1 k + L 2 j * b 2 k

private theorem entry_apply (L b : Thin) (v : Bit2) (j : Fin 2) :
    bt L (thinMul b v) j = entry L b j 0 * v 0 + entry L b j 1 * v 1 := by
  change (∑ i, (∑ k, b i k * v k) * L i j) = _
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, entry]
  ring

private theorem section_iff (L b : Thin) :
    (∀ v : Bit2, bt L (thinMul b v) = v) ↔
      entry L b 0 0 = 1 ∧ entry L b 1 1 = 1 ∧ entry L b 0 1 = 0 ∧ entry L b 1 0 = 0 := by
  constructor
  · intro h
    have h0 (j : Fin 2) := congrFun (h ![1, 0]) j
    have h1 (j : Fin 2) := congrFun (h ![0, 1]) j
    exact ⟨by simpa [entry_apply] using h0 0, by simpa [entry_apply] using h1 1,
      by simpa [entry_apply] using h1 0, by simpa [entry_apply] using h0 1⟩
  · rintro ⟨h00, h11, h01, h10⟩ v
    funext j
    rw [entry_apply]
    fin_cases j <;> simp [h00, h11, h01, h10]

private theorem trace_outer (L : Thin) (d : Vec) (v : Bit2) :
    entry L (fun i j => d i * v j) 0 0 + entry L (fun i j => d i * v j) 1 1 =
      dotProduct v (bt L d) := by
  change _ = ∑ j, v j * ∑ i, d i * L i j
  simp only [Fin.sum_univ_two, Fin.sum_univ_three, entry]
  ring

/-- Membership is an identity-matrix test or a rank-one trace test. -/
private def poolTest (l x : Six) : Prop :=
  let M := entry (thinOf l) (thinOf x)
  (M 0 0 = 1 ∧ M 1 1 = 1 ∧ M 0 1 = 0 ∧ M 1 0 = 0) ∨
    (¬ mark highMask x ∧ M 0 0 + M 1 1 = 1)

private instance (l x : Six) : Decidable (poolTest l x) := by
  unfold poolTest
  infer_instance

private theorem poolTest_iff (l x : Six) : poolTest l x ↔ pool (thinOf l) (thinOf x) := by
  unfold poolTest pool
  rw [section_iff, low_factor]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨⟨d, v, he⟩, ht⟩
    rw [he, trace_outer] at ht
    exact ⟨d, v, he, ht⟩
  · rintro ⟨d, v, he, ht⟩
    exact ⟨⟨d, v, he⟩, by rw [he, trace_outer, ht]⟩

theorem poolMask_iff {l : Six} (hl : mark highMask l) (x : Six) :
    mark (poolMask l) x ↔ pool (thinOf l) (thinOf x) := by
  rw [← poolTest_iff]
  revert l x
  decide +kernel

theorem pool_sizes {l : Six} (h : mark highMask l) :
    (Finset.univ.filter (mark (poolMask l))).card = 16 ∧
      ((Finset.univ.filter (mark (poolMask l))).filter (mark highMask)).card = 4 := by
  revert l
  decide +kernel

end Lower28
