module
public import Lower28.Count

@[expose] public section

namespace Lower28

def reduced (A : Labels) (u : Vec) (i : Fin 27) : Vec → Vec :=
  fun p => if dotProduct p u = 0 then project A p i else 0

def PivotCover (A : Labels) (C : Code) (u : Vec) (I P : Slots) : Prop :=
  P ⊆ I ∧ P.card = 4 ∧ (∀ j ∈ P, reduced A u j ≠ 0) ∧
  (∀ i ∈ I, reduced A u i = 0 ∨ ∃ j ∈ P, reduced A u i = reduced A u j) ∧
  (∀ Q : Slots, Q ⊆ P → Q.card ≤ dim (onSlots C
    (I.filter fun i => reduced A u i = 0 ∨ ∃ j ∈ Q, reduced A u i = reduced A u j)))

def PurePivotCover (A : Labels) (C : Code) (u : Vec) (I P : Slots) : Prop :=
  P ⊆ I ∧ P.card = 4 ∧ (∀ j ∈ P, reduced A u j ≠ 0) ∧
  (∀ i ∈ I, reduced A u i = 0 ∨ ∃ j ∈ P, reduced A u i = reduced A u j) ∧
  (∀ Q : Slots, Q ⊆ P → Q.card ≤ dim (onSlots C
    (I.filter fun i => reduced A u i = 0 ∨ ∃ j ∈ Q, reduced A u i = reduced A u j) ⊓ pure u))

def Dominant (A : Labels) (u : Vec) (I : Slots) : Prop :=
  ∃ f g : Vec → Vec, (∀ i ∈ I, reduced A u i = 0 ∨ reduced A u i = f ∨ reduced A u i = g) ∧
    14 ≤ (I.filter fun i => reduced A u i = 0 ∨ reduced A u i = f).card

theorem reduced_zero_le (A : Labels) (u : Vec)
    (hsil : ∀ p ≠ 0, (fibre (project A p) 0).card ≤ 7) :
    (Finset.univ.filter fun i => reduced A u i = 0).card ≤ 7 := by
  obtain ⟨p, hp, hpu, _⟩ := common_normal u u
  refine (Finset.card_le_card ?_).trans (hsil p hp)
  intro i hi
  have e := congrFun (Finset.mem_filter.mp hi).2 p
  simp only [reduced, hpu, ↓reduceIte, Pi.zero_apply] at e
  simp [fibre, e]

end Lower28
