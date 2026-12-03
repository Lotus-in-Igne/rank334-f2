module
public import Lower28.PencilExterior
public import Lower28.PencilScalar
public import Lower28.PencilTriple
public import Lower28.PencilCount
public import Lower28.PencilCapacity
public import Lower28.PencilEleven
public import Lower28.PencilUpper
public import Lower28.PencilFacts

@[expose] public section
namespace Lower28.Pencil

open scoped BigOperators

/-- On the common zeros of one pencil, the two pure subcodes are
constrained by the rank and length of the scalar contractions.
The only ambiguous case has length eleven and two dimensions on each side. -/
theorem joint_one (H : Facts) (F : FourCase) {x : Vec} (hx : x ≠ 0)
    (S : Slots) (hi : F.active ⊆ S) (hb : onSlots F.B S ≤ pure x)
    (hc : onSlots F.C S ≤ pure F.u)
    (hn : S.card ≤ 7 + dim (onSlots F.B S) + dim (onSlots F.C S)) :
    dim (onSlots F.B S) ≤ 1 := by
  have hs := exterior_seven H
  obtain ⟨b4, b2, b3, bfour, short⟩ := pure_cap H hs (transpose_identities F.ht) hx S hb
  obtain ⟨c4, c2, c3, cfour, cshort⟩ := pure_cap H hs F.ht F.hu S hc
  clear cshort
  have csmall : dim (onSlots F.C S) ≤ 3 := by
    by_contra! hn'
    have he : dim (onSlots F.C S) = 4 := by omega
    have cnt := exterior_count hs F S hc hi
    rw [he] at cnt
    omega
  by_contra! hd
  have hn' : S.card = 11 := by clear short; omega
  have hd' : 2 ≤ dim (onSlots F.C S) := by clear short; omega
  obtain ⟨v, hv, hj⟩ := short hd hn'.le
  let G : FourCase := ⟨flip F.A, F.C, F.B, x, v, transpose_identities F.ht, hv, F.hC, F.hB⟩
  have he (D : FourCase) (Y : Rect) (hy : Y ∈ pure D.u)
      (hl : (hits (D.C Y) \ D.active).card = 7) : wt (D.C Y) = 9 :=
    (exterior_seven_exact H D Y hy hl).1
  obtain ⟨W, hw, hm, _⟩ := eleven_weights hs F S hc hd' hn' hi he
  exact no_joint_eleven H F S hi hn' ⟨W, hw, hm⟩ G rfl hj
    (eleven_weights hs G S hb hd hn' hj he) (exterior_seven_label_sum H F)

private theorem common_le (a : RowLabels) (X : RowBox) (B : Code) :
    onSlots B (joint a X) ≤ onSlots B (silent a X) := by
  intro Y hY i hi
  exact hY i (fun h => hi (Finset.mem_inter.mp h).1)

/-- Every site outside the common zeros contributes exactly two hits
across the three tests. -/
theorem triple_bound (H : Facts) (F : FourCase) (e : RowChart F.u)
    (X : RowBox) (h : high X) :
    let a := e.labels F.A
    2 * (joint a X).card ≤ 15 + (excess F.C a X +
      excess F.C a (turn X) + excess F.C a (turn (turn X))) := by
  let a := e.labels F.A
  have hi : F.active ⊆ joint a X := by
    intro i h₀
    have hz : a i = 0 := ((projected_labels H F e).1 i).mp h₀
    simp only [joint, Finset.mem_inter, mem_silent, hz]
    simp [rowPair]
  obtain ⟨r₁, c₁, x, hx, b₁, b₂, b₃⟩ := scalar_two F e X h
  obtain ⟨r₂, c₂, _⟩ := scalar_two F e (turn X) (high_turn h)
  obtain ⟨r₃, c₃, _⟩ := scalar_two F e (turn (turn X)) (high_turn (high_turn h))
  have b := cyclic_dim F.B a X (pure x) b₁ b₂ b₃
  have c := cyclic_dim F.C a X (pure F.u) c₁ c₂ c₃
  rw [pure_dim hx] at b
  rw [pure_dim F.hu] at c
  have cnt := cyclic_card a X
  unfold a at b c cnt
  have hj := joint_one H F hx (joint (e.labels F.A) X) hi
    ((common_le a X F.B).trans b₁) ((common_le a X F.C).trans c₁) (by omega)
  dsimp only [excess]
  omega

set_option maxRecDepth 4096 in
theorem card_tests : tests.card = 42 := by decide +kernel

theorem lower_bound (H : Facts) (F : FourCase) (e : RowChart F.u) :
    let a := e.labels F.A
    4 * countHigh a ≤ (∑ X ∈ tests, excess F.C a X) + 6 := by
  let a := e.labels F.A
  let f := excess F.C a
  have h : (∑ X ∈ tests, 2 * (joint a X).card) ≤
      ∑ X ∈ tests, (15 + (f X + f (turn X) + f (turn (turn X)))) := by
    exact Finset.sum_le_sum fun X hx => triple_bound H F e X (Finset.mem_filter.mp hx).2
  rw [← Finset.mul_sum, Finset.sum_add_distrib, cyclic_sum, Finset.sum_const,
    smul_eq_mul, card_tests, joint_count H F e] at h
  change 4 * countHigh (e.labels F.A) ≤ (∑ X ∈ tests, f X) + 6
  omega

/-- The two incidence counts are incompatible on every four-site test. -/
theorem exclude_four (H : Facts) (F : FourCase) : False := by
  obtain ⟨e⟩ := RowChart.nonempty F.hu
  obtain ⟨hz, hi⟩ := projected_labels H F e
  have hd : Distinct (e.labels F.A) F.exterior :=
    ⟨fun i h he => (Finset.mem_compl.mp h) ((hz i).mpr he), hi⟩
  have up := upper_bound F (e.labels F.A) (exterior_seven H) hd
    (fun i => (hz i).mp) (high_count H F e)
    (fun X hx => (scalar_two F e X (Finset.mem_filter.mp hx).2).2.1)
  exact (not_lt_of_ge (lower_bound H F e)) up

end Lower28.Pencil
