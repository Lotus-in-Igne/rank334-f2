module
public import Lower28.MaskTree

@[expose] public section

namespace Lower28
namespace MaskProof

private def bit (x : Six) : ℕ := 2 ^ x.val
private def full : ℕ := 2 ^ 64 - 1

private theorem mark_bit (x y : Six) : mark (bit x) y ↔ y = x := by
  rw [mark, bit, Nat.testBit_two_pow, decide_eq_true_eq, Fin.ext_iff, eq_comm]

private theorem mark_full (x : Six) : mark full x := by
  rw [mark, full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact x.isLt

private theorem mark_or (m n : ℕ) (x : Six) : mark (m ||| n) x ↔ mark m x ∨ mark n x := by
  simp only [mark, Nat.testBit_or, Bool.or_eq_true]

private theorem mark_and (m n : ℕ) (x : Six) : mark (m &&& n) x ↔ mark m x ∧ mark n x := by
  simp only [mark, Nat.testBit_and, Bool.and_eq_true]

private def mask : List Six → ℕ
  | [] => 0
  | x :: xs => bit x ||| mask xs

private theorem mark_mask (xs : List Six) (x : Six) : mark (mask xs) x ↔ x ∈ xs := by
  induction xs with
  | nil => simp [mask, mark]
  | cons y ys ih => simp only [mask, mark_or, mark_bit, ih, List.mem_cons]

private def blocked (x : Six) : List (Fin 245) → ℕ
  | [] => 0
  | i :: is =>
    (if mark (pairMask i) x then pairMask i ^^^ bit x else 0) ||| blocked x is

private theorem blocked_sound {D : Finset Six}
    (hp : ∀ i, (D.filter (mark (pairMask i))).card ≤ 1) {x y : Six} (hx : x ∈ D) (hy : y ∈ D)
    (ids : List (Fin 245)) : ¬mark (blocked x ids) y := by
  induction ids with
  | nil => simp [blocked, mark]
  | cons i is ih =>
    rw [blocked, mark_or, not_or]
    refine ⟨?_, ih⟩
    by_cases h : mark (pairMask i) x
    · rw [if_pos h]
      have he : mark (pairMask i) y ↔ y = x := by
        refine ⟨fun h' => ?_, fun e => e ▸ h⟩
        exact Finset.card_le_one_iff.mp (hp i)
          (Finset.mem_filter.mpr ⟨hy, h'⟩) (Finset.mem_filter.mpr ⟨hx, h⟩)
      have heq : (pairMask i).testBit y.val = (bit x).testBit y.val :=
        Bool.eq_iff_iff.mpr (he.trans (mark_bit x y).symm)
      simp [mark, Nat.testBit_xor, heq]
    · rw [if_neg h]
      simp [mark]

set_option maxRecDepth 4096 in
private theorem checked_neighbors : ∀ x, (neighbors x).1 = blocked x (neighbors x).2 := by
  decide +kernel

private abbrev EdgeOK (known : ℕ) (x : Six) (e : Edge) : Prop :=
  mark known e.left ∧ mark known e.right ∧
  e.left ≠ e.right ∧ e.left ≠ x ∧ e.left ≠ e.leaf ∧
  e.right ≠ x ∧ e.right ≠ e.leaf ∧ x ≠ e.leaf ∧
  mark (quadMask e.witness) e.left ∧ mark (quadMask e.witness) e.right ∧
  mark (quadMask e.witness) x ∧ mark (quadMask e.witness) e.leaf

private theorem edge_sound {D : Finset Six}
    (hq : ∀ i, (D.filter (mark (quadMask i))).card ≤ 3)
    {known : ℕ} (hk : ∀ y, mark known y → y ∈ D) {x : Six} {e : Edge}
    (h : EdgeOK known x e) (hx : x ∈ D) : e.leaf ∉ D := by
  intro hy
  obtain ⟨hl, hr, hlr, hlx, hly, hrx, hry, hxy, ml, mr, mx, my⟩ := h
  have hsub : {e.left, e.right, x, e.leaf} ⊆ D.filter (mark (quadMask e.witness)) := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter]
    exact ⟨⟨hk _ hl, ml⟩, ⟨hk _ hr, mr⟩, ⟨hx, mx⟩, ⟨hy, my⟩⟩
  have hcard := (Finset.card_le_card hsub).trans (hq e.witness)
  simp [hlr, hlx, hly, hrx, hry, hxy] at hcard

private def sites (s : Star) : List Six := s.center :: s.edges.map Edge.leaf

private def starOK (known n : ℕ) (s : Star) : Bool :=
  decide (s.edges.length ≤ n) && s.edges.all fun e => decide (EdgeOK known s.center e)

/-- A selected center excludes all leaves. Without the center the star
contributes at most one selected site per edge. -/
private theorem star_bound {D : Finset Six}
    (hq : ∀ i, (D.filter (mark (quadMask i))).card ≤ 3)
    {known n : ℕ} (hk : ∀ y, mark known y → y ∈ D) (hn : 0 < n)
    (s : Star) (hs : starOK known n s = true) :
    (D ∩ (sites s).toFinset).card ≤ n ∧
      (s.center ∈ D → (D ∩ (sites s).toFinset).card ≤ 1) := by
  simp only [starOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  by_cases hc : s.center ∈ D
  · have hsub : D ∩ (sites s).toFinset ⊆ {s.center} := by
      intro y hy
      obtain ⟨hyD, hys⟩ := Finset.mem_inter.mp hy
      simp only [List.mem_toFinset, sites, List.mem_cons, List.mem_map] at hys
      rcases hys with e | ⟨e, he, rfl⟩
      · exact Finset.mem_singleton.mpr e
      · exact (edge_sound hq hk (hs.2 e he) hc hyD).elim
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hcard
    exact ⟨hcard.trans hn, fun _ => hcard⟩
  · have hsub : D ∩ (sites s).toFinset ⊆ (s.edges.map Edge.leaf).toFinset := by
      intro y hy
      obtain ⟨hyD, hys⟩ := Finset.mem_inter.mp hy
      have hne : y ≠ s.center := fun e => hc (e ▸ hyD)
      simpa [sites, hne] using hys
    have hcard := (Finset.card_le_card hsub).trans (s.edges.map Edge.leaf).toFinset_card_le
    rw [List.length_map] at hcard
    exact ⟨hcard.trans hs.1, fun h => (hc h).elim⟩

private def check : Tree → ℕ → ℕ → Bool
  | .few x y, _, ban => decide (highMask &&& (ban ||| mask [x, y]) = highMask)
  | .split x yes no, known, ban =>
    check yes (known ||| bit x) (ban ||| (neighbors x).1) && check no known (ban ||| bit x)
  | .finish n l rest a b c, known, ban =>
    starOK known n a && starOK known n b && starOK known n c &&
    decide (0 < n ∧ rest.length + 2 * n ≤ 13 ∧
      ban ||| mask (rest ++ sites a ++ sites b ++ sites c) = full ∧
      (n = 1 ∨ mark highMask l ∧ ban ||| poolMask l ||| mask [a.center, b.center, c.center] = full))

/-- A terminal certificate covers the remaining labels by three stars and
a residual list. This upper bound allows overlaps between the four groups. -/
private theorem covered_size (D : Finset Six) (rest : List Six) (a b c : Star)
    (h : ∀ x ∈ D, x ∈ rest ++ sites a ++ sites b ++ sites c) :
    D.card ≤ rest.length + (D ∩ (sites a).toFinset).card +
      (D ∩ (sites b).toFinset).card + (D ∩ (sites c).toFinset).card := by
  let A := D ∩ (sites a).toFinset
  let B := D ∩ (sites b).toFinset
  let C := D ∩ (sites c).toFinset
  have hsub : D ⊆ rest.toFinset ∪ A ∪ B ∪ C := by
    intro x hx
    simpa only [A, B, C, Finset.mem_union, Finset.mem_inter, List.mem_toFinset, hx, true_and,
      List.mem_append] using h x hx
  have hle := Finset.card_le_card hsub
  have h₁ := Finset.card_union_le rest.toFinset A
  have h₂ := Finset.card_union_le (rest.toFinset ∪ A) B
  have h₃ := Finset.card_union_le (rest.toFinset ∪ A ∪ B) C
  have hr := rest.toFinset_card_le
  change D.card ≤ rest.length + A.card + B.card + C.card
  omega

/-- Selected and excluded bits record the decisions along the path.
The checker verifies both children of every split. -/
private theorem check_sound {D : Finset Six} (hd : D.card = 15)
    (hh : 3 ≤ (D.filter (mark highMask)).card)
    (hp : ∀ i, (D.filter (mark (pairMask i))).card ≤ 1)
    (hq : ∀ i, (D.filter (mark (quadMask i))).card ≤ 3)
    (t : Tree) (known ban : ℕ) (hk : ∀ x, mark known x → x ∈ D)
    (hb : ∀ x ∈ D, ¬mark ban x) (hok : check t known ban = true) :
    ∃ l : Six, mark highMask l ∧ ∀ d ∈ D, mark (poolMask l) d := by
  induction t generalizing known ban with
  | few x y =>
    simp only [check, decide_eq_true_eq] at hok
    have hsub : D.filter (mark highMask) ⊆ {x, y} := by
      intro i hi
      obtain ⟨hiD, hiH⟩ := Finset.mem_filter.mp hi
      rw [← hok, mark_and, mark_or] at hiH
      have hi' := hiH.2.resolve_left (hb i hiD)
      simpa [mark_mask] using hi'
    have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  | split x yes no ihy ihn =>
    simp only [check, Bool.and_eq_true] at hok
    by_cases hx : x ∈ D
    · refine ihy _ _ ?_ ?_ hok.1
      · intro y hy
        rw [mark_or, mark_bit] at hy
        exact hy.elim (hk y) fun e => e ▸ hx
      · intro y hy
        rw [mark_or, not_or, checked_neighbors]
        exact ⟨hb y hy, blocked_sound hp hx hy _⟩
    · refine ihn _ _ hk ?_ hok.2
      intro y hy
      rw [mark_or, mark_bit, not_or]
      exact ⟨hb y hy, fun e => hx (e ▸ hy)⟩
  | finish n l rest a b c =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨ha, hb'⟩, hc⟩, hn, hlen, hcover, hpool⟩ := hok
    have hsize := covered_size D rest a b c (by
      intro x hx
      have he := mark_full x
      rw [← hcover, mark_or, mark_mask] at he
      exact he.resolve_left (hb x hx))
    obtain ⟨ha₁, ha₂⟩ := star_bound hq hk hn a ha
    obtain ⟨hb₁, hb₂⟩ := star_bound hq hk hn b hb'
    obtain ⟨hc₁, hc₂⟩ := star_bound hq hk hn c hc
    -- Three edges allow only fourteen sites. Larger stars also allow
    -- only fourteen whenever even one center is selected.
    rcases hpool with hbad | ⟨hl, he⟩
    · omega
    refine ⟨l, hl, ?_⟩
    intro x hx
    have hmark := mark_full x
    rw [← he, mark_or, mark_or, mark_mask] at hmark
    rcases hmark with hmark | hcenter
    · exact hmark.resolve_left (hb x hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcenter
    rcases hcenter with rfl | rfl | rfl
    · have := ha₂ hx
      omega
    · have := hb₂ hx
      omega
    · have := hc₂ hx
      omega

set_option maxRecDepth 8192 in
private theorem checked_tree : check certificate 0 (bit 0) = true := by
  decide +kernel

end MaskProof

/-- The pair and quadruple caps force the fifteen labels into one high pool. -/
theorem mask_covers : MaskCovers := by
  intro D hd hzero hh hp hq
  refine MaskProof.check_sound hd hh hp hq MaskProof.certificate _ _ ?_ ?_ MaskProof.checked_tree
  · simp [mark]
  · intro x hx
    rw [MaskProof.mark_bit]
    exact fun h => hzero (h ▸ hx)

end Lower28
