module
public import Lower28.Reduced
public import Lower28.Capacity
public import Lower28.LocalCapacity

@[expose] public section

namespace Lower28

/-- If every split into two pairs shares a label, at least three pivots have the
same label. First find a repeated label, then split off the pair carrying it. -/
private theorem triple_of_shared_label {β : Type*} (r : Fin 27 → β) {P : Slots}
    (h4 : P.card = 4)
    (hshared : ∀ Q : Slots, Q ⊆ P → Q.card = 2 →
      ∃ i ∈ Q, ∃ j ∈ P \ Q, r i = r j) :
    ∃ (T : Slots) (f : β), T ⊆ P ∧ T.card = 3 ∧ ∀ j ∈ T, r j = f := by
  obtain ⟨Q, hQP, h2⟩ := Finset.exists_subset_card_eq (show 2 ≤ P.card by omega)
  obtain ⟨i, hi, j, hj, heq⟩ := hshared Q hQP h2
  obtain ⟨hjP, hjQ⟩ := Finset.mem_sdiff.mp hj
  have hij : i ≠ j := fun e => hjQ (e ▸ hi)
  have hpair : {i, j} ⊆ P := Finset.insert_subset (hQP hi) (Finset.singleton_subset_iff.mpr hjP)
  have hlabel : ∀ a ∈ ({i, j} : Slots), r a = r i := by simp [heq]
  obtain ⟨a, ha, k, hk, hak⟩ := hshared {i, j} hpair (Finset.card_pair hij)
  obtain ⟨hkP, hkpair⟩ := Finset.mem_sdiff.mp hk
  refine ⟨insert k {i, j}, r i, Finset.insert_subset hkP hpair, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hkpair, Finset.card_pair hij]
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hak.symm.trans (hlabel a ha)
    · exact hlabel b hb

private def pivotSites (A : Labels) (u : Vec) (I Q : Slots) : Slots :=
  I.filter fun i => reduced A u i = 0 ∨ ∃ j ∈ Q, reduced A u i = reduced A u j

/-- Capacity excludes a split into two pairs with disjoint sets of labels.
The resulting triple forces at least fourteen sites of its label or zero. -/
private theorem dominant_of_cap {A : Labels} {u : Vec} {I P : Slots}
    (hsil : ∀ p ≠ 0, (fibre (project A p) 0).card ≤ 7)
    (hs : I.card ≤ 16) (h4 : P.card = 4)
    (hrep : ∀ i ∈ I, reduced A u i = 0 ∨ ∃ j ∈ P, reduced A u i = reduced A u j)
    (hcap : ∀ Q : Slots, Q ⊆ P → Q.card ≤ cap (pivotSites A u I Q).card) :
    Dominant A u I := by
  classical
  let S := pivotSites A u I
  have sizes (Q : Slots) (hQ : Q ⊆ P) :
      (Q.card = 2 → 12 ≤ (S Q).card) ∧ (Q.card = 3 → 14 ≤ (S Q).card) := by
    have hb : Q.card ≤ cap (S Q).card := hcap Q hQ
    unfold cap at hb
    split_ifs at hb <;> omega
  have shared (Q : Slots) (hQ : Q ⊆ P) (h2 : Q.card = 2) :
      ∃ i ∈ Q, ∃ j ∈ P \ Q, reduced A u i = reduced A u j := by
    by_contra hn
    have hrest : (P \ Q).card = 2 := by rw [Finset.card_sdiff_of_subset hQ, h4, h2]
    have hleft := (sizes Q hQ).1 h2
    have hright := (sizes (P \ Q) Finset.sdiff_subset).1 hrest
    have hunion : (S Q ∪ S (P \ Q)).card ≤ 16 := by
      refine (Finset.card_le_card ?_).trans hs
      exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hinter : (S Q ∩ S (P \ Q)).card ≤ 7 := by
      refine (Finset.card_le_card ?_).trans (reduced_zero_le A u hsil)
      intro i hi
      obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.mp hl).2 with hz | ⟨j, hj, hij⟩
      · exact hz
      rcases (Finset.mem_filter.mp hr).2 with hz | ⟨k, hk, hik⟩
      · exact hz
      exact (hn ⟨j, hj, k, hk, hij.symm.trans hik⟩).elim
    have hsum := Finset.card_union_add_card_inter (S Q) (S (P \ Q))
    omega
  obtain ⟨T, f, hTP, h3, hf⟩ := triple_of_shared_label (reduced A u) h4 shared
  have hrest : (P \ T).card = 1 := by rw [Finset.card_sdiff_of_subset hTP, h4, h3]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hrest
  refine ⟨f, reduced A u k, ?_, ?_⟩
  · intro i hi
    rcases hrep i hi with hz | ⟨j, hj, hij⟩
    · exact Or.inl hz
    by_cases hjT : j ∈ T
    · exact Or.inr (Or.inl (hij.trans (hf j hjT)))
    · have hjk : j ∈ P \ T := Finset.mem_sdiff.mpr ⟨hj, hjT⟩
      rw [hk, Finset.mem_singleton] at hjk
      exact Or.inr (Or.inr (hjk ▸ hij))
  · refine ((sizes T hTP).2 h3).trans (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨hiI, hiT⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hiI, ?_⟩
    rcases hiT with hz | ⟨j, hj, hij⟩
    · exact Or.inl hz
    · exact Or.inr (hij.trans (hf j hj))

/-- A pivot cover is dominant when the code has minimum distance eight. -/
theorem pivots_dominant {A : Labels} {C : Code} (hc : distance8 C)
    (hsil : ∀ p ≠ 0, (fibre (project A p) 0).card ≤ 7)
    {u : Vec} {I P : Slots} (hs : I.card ≤ 16) (h : PivotCover A C u I P) :
    Dominant A u I := by
  obtain ⟨_, h4, _, hrep, hdim⟩ := h
  refine dominant_of_cap hsil hs h4 hrep fun Q hQ => ?_
  exact (hdim Q hQ).trans (capacity C (pivotSites A u I Q) hc)

/-- For a pure pivot cover, distance eight on the pure spaces suffices. -/
theorem pivots_dominant_pure {A : Labels} {C : Code} (hc : pureEight C)
    (hsil : ∀ p ≠ 0, (fibre (project A p) 0).card ≤ 7)
    {u : Vec} {I P : Slots} (hs : I.card ≤ 16) (h : PurePivotCover A C u I P) :
    Dominant A u I := by
  obtain ⟨_, h4, _, hrep, hdim⟩ := h
  refine dominant_of_cap hsil hs h4 hrep fun Q hQ => ?_
  let J := pivotSites A u I Q
  have hd : distanceOn C (onSlots C J ⊓ pure u) := fun Y hY => hc u Y hY.2
  exact (hdim Q hQ).trans (capacity_on C (onSlots C J ⊓ pure u) J hd inf_le_left)

end Lower28
