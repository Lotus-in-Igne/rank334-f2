module
public import Lower28.Reduced
public import Lower28.Scalar

@[expose] public section

open scoped BigOperators

namespace Lower28

open LinearMap (ker range)

/-- Restrict the column pairing to normals of `u` and extend it by zero. -/
private def normalColumn (u y : Vec) : Vec →ₗ[K] (Vec → Vec) where
  toFun d p := if dotProduct p u = 0 then dotProduct p d • y else 0
  map_add' d e := by
    funext p
    by_cases h : dotProduct p u = 0 <;> simp [h, dotProduct_add, add_smul]
  map_smul' a d := by
    funext p
    by_cases h : dotProduct p u = 0 <;> simp [h, dotProduct_smul, mul_smul]

private lemma normal_separation : ∀ u d : Vec,
    (∀ p : Vec, dotProduct p u = 0 → dotProduct p d = 0) → d = 0 ∨ d = u := by
  decide +kernel

private lemma normalColumn_rank {u y : Vec} (hu : u ≠ 0) (hy : y ≠ 0) :
    2 ≤ Module.finrank K (range (normalColumn u y)) := by
  have hker : ker (normalColumn u y) ≤ Submodule.span K {u} := by
    intro d hd
    have ho (p : Vec) (hp : dotProduct p u = 0) : dotProduct p d = 0 := by
      have e := congrFun (show normalColumn u y d = 0 from hd) p
      simpa [normalColumn, hp, hy] using e
    rcases normal_separation u d ho with rfl | rfl
    · exact Submodule.zero_mem _
    · exact Submodule.mem_span_singleton_self _
  have hle := Submodule.finrank_mono hker
  rw [finrank_span_singleton hu] at hle
  have hr := (normalColumn u y).finrank_range_add_finrank_ker
  rw [show Module.finrank K Vec = 3 by simp [Vec]] at hr
  omega

/-- Testing the row identity against a rectangle with just column `j` filled
expresses the projected column pairing in the reduced labels. -/
private lemma column_expansion {A : Labels} {B C : Code} (ht : Identities A B C)
    (u : Vec) (Y : Rect) (j : Fin 4) (d : Vec) :
    let Z : Rect := fun s => Pi.single j (d s)
    normalColumn u (fun r => Y r j) d = ∑ i, (B Y i * C Z i) • reduced A u i := by
  intro Z
  funext p r
  by_cases hp : dotProduct p u = 0
  · have heval : evalRow p Z = Pi.single j (dotProduct p d) := by
      funext k
      by_cases hk : k = j
      · subst k
        simp [evalRow, Z, dotProduct]
      · simp [evalRow, Z, hk]
    have hrow : evalRow (Pi.single r 1) Y = Y r := by
      funext k
      exact single_one_dotProduct r (fun t => Y t k)
    have h := ht p (Pi.single r 1) Y Z
    rw [hrow, heval, dotProduct_single] at h
    simpa [normalColumn, reduced, hp, response, Finset.sum_apply,
      mul_comm, mul_left_comm, mul_assoc] using h.symm
  · simp [normalColumn, reduced, hp, Finset.sum_apply]

/-- A dominant reduced label would vanish on a nonzero normal, forcing
at least fourteen silent slots in that row. -/
theorem no_dominant {A : Labels} {B C : Code} (ht : Identities A B C)
    (hsil : ∀ p ≠ 0, (fibre (project A p) 0).card ≤ 7)
    {u : Vec} (hu : u ≠ 0) {I : Slots} (hs : I.card = 16) (hd : Dominant A u I) : False := by
  classical
  have hpos : 1 ≤ dim (onSlots B I) := by
    have h := erase_bound B Iᶜ
    rw [compl_compl, Finset.card_compl, Fintype.card_fin, hs] at h
    omega
  obtain ⟨Y, hY, hne⟩ := (Submodule.ne_bot_iff _).mp (Submodule.one_le_finrank_iff.mp hpos)
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hr
  let y : Vec := fun t => Y t j
  have hy : y ≠ 0 := fun h => hj (congrFun h r)
  obtain ⟨f, g, hcover, hmany⟩ := hd
  let W := Submodule.span K (Set.range ![f, g])
  have hf : f ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have hg : g ∈ W := Submodule.subset_span ⟨1, rfl⟩
  have hle : range (normalColumn u y) ≤ W := by
    rintro _ ⟨d, rfl⟩
    rw [column_expansion ht u Y j d]
    apply W.sum_mem
    intro i _
    by_cases hi : i ∈ I
    · apply W.smul_mem
      rcases hcover i hi with h | h | h
      · rw [h]; exact W.zero_mem
      · rw [h]; exact hf
      · rw [h]; exact hg
    · simp [hY i hi]
  have hW : Module.finrank K W ≤ 2 := finrank_range_le_card ![f, g]
  have heq := Submodule.eq_of_le_of_finrank_le hle (hW.trans (normalColumn_rank hu hy))
  rw [← heq] at hf
  obtain ⟨d, hd⟩ := hf
  obtain ⟨p, hp, hpu, hpd⟩ := common_normal u d
  have hf0 : f p = 0 := by rw [← hd]; simp [normalColumn, hpu, hpd]
  have hsub : (I.filter fun i => reduced A u i = 0 ∨ reduced A u i = f) ⊆
      fibre (project A p) 0 := by
    intro i hi
    have hz : reduced A u i p = 0 := by
      rcases (Finset.mem_filter.mp hi).2 with h | h <;> simp [h, hf0]
    simp only [reduced, hpu, ↓reduceIte] at hz
    simp [fibre, hz]
  have := hmany.trans ((Finset.card_le_card hsub).trans (hsil p hp))
  omega

end Lower28
