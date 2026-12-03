module
public import Lower28.Annihilator
public import Lower28.Direct
public import Lower28.Dominance
public import Lower28.Pivots
public import Lower28.RowProof
public import Lower28.Silent

@[expose] public section

namespace Lower28

theorem fullLine_of_eight {A : Labels} {B C : Code}
    (ht : Identities A B C) (hb : distance8 B) (hc : distance8 C) : fullLine C := by
  have hs : ∀ p ≠ 0, (fibre (project A p) 0).card ≤ 7 :=
    fun p hp => silent_seven hp (ht p) hb hc
  intro u hu I hi
  by_contra hn
  have h16 : I.card ≤ 16 := by omega
  obtain ⟨hi', P, hp⟩ := short_pivots ht hc hs hu hi h16
  exact no_dominant ht hs hu hi' (pivots_dominant hc hs h16 hp)

private theorem short_of_eight {A : Labels} {B C : Code}
    (ht : Identities A B C) (hb : distance8 B) (hc : distance8 C)
    (hf : fullLine B) : ShortBound A C := by
  intro p x hp hx I hi hs
  have h9 := nine hp (ht p) hb hc hf
  exact direct_small hp hx (ht p) hb hc (silent_five hp (ht p) hb hc h9) h9 hi hs

theorem exclude_distance8 {A : Labels} {B C : Code}
    (ht : Identities A B C) (hb : distance8 B) (hc : distance8 C) : False := by
  have ht' := transpose_identities ht
  have hf := fullLine_of_eight ht' hc hb
  exact exclude_short ht hb hc hf (short_of_eight ht hb hc hf)
    (short_of_eight ht' hc hb (fullLine_of_eight ht hb hc))

/-- Any length-27 formula would have a short nonzero rectangular test. -/
theorem short_test_of_computes {A : Labels} {b c : Fin 27 → Rect} (h : Computes A b c) :
    (∃ Y ≠ 0, wt (rectCode b Y) ≤ 7) ∨ (∃ Z ≠ 0, wt (rectCode c Z) ≤ 7) := by
  by_contra! he
  apply exclude_distance8 (contraction h)
  · intro Y hY
    exact he.1 Y hY
  · intro Z hZ
    exact he.2 Z hZ

end Lower28
