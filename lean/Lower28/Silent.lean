module
public import Lower28.Capacity
public import Lower28.Fibre
public import Lower28.Simplex
public import Lower28.Weak

@[expose] public section

open scoped BigOperators

namespace Lower28

variable {p : Vec} {α : Row} {B C : Code}

private def directions : Finset Vec := Finset.univ.erase 0

private lemma card_directions : directions.card = 7 := by
  simp [directions, Vec, K]

private def groupSlots (α : Row) (v : Vec) : Slots :=
  Finset.univ.filter fun i => α i = v

private lemma card_fibre {v : Vec} (hv : v ≠ 0) :
    (fibre α v).card = (fibre α 0).card + (groupSlots α v).card := by
  have he : fibre α v = fibre α 0 ∪ groupSlots α v := by
    ext i
    simp [fibre, groupSlots]
  rw [he, Finset.card_union_of_disjoint]
  simp +contextual [Finset.disjoint_left, fibre, groupSlots, hv.symm]

private lemma total_groups (α : Row) :
    (∑ v ∈ directions, (groupSlots α v).card) + (fibre α 0).card = 27 := by
  have he : fibre α 0 = groupSlots α 0 := by simp [fibre, groupSlots]
  rw [he, directions, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  unfold groupSlots
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

private lemma silent_subset (α : Row) (v : Vec) : fibre α 0 ⊆ fibre α v := by
  intro i hi
  simp only [fibre, Finset.mem_filter, Finset.mem_univ, true_and, or_self] at hi ⊢
  exact Or.inl hi

/-- A word supported on the silent slots comes from a matrix on every pure line. -/
theorem onSlots_silent (hp : p ≠ 0) (ht : RowIdentity p α B C) :
    onSlots B (fibre α 0) = ⊥ := by
  apply bot_unique
  intro Y hY
  change Y = 0
  funext i j
  obtain ⟨k, hk⟩ := exists_ne i
  let v : Vec := Pi.single k 1
  have hv : v ≠ 0 := by simp [v]
  have hs : Y ∈ onSlots B (fibre α v) :=
    fun r hr => hY r (fun h => hr (silent_subset α v h))
  obtain ⟨w, hw⟩ := fibre_pure hp hv ht hs
  rw [← hw]
  simp [lineMap, v, hk.symm]

private lemma soft_of_distance8 (hc : distance8 C) (I : Slots) :
    dim (onSlots C I ⊓ plane p) ≤ softCap I.card := by
  have hq : dim (onSlots C I ⊓ plane p) ≤ dim (onSlots C I) :=
    Submodule.finrank_mono inf_le_left
  refine (hq.trans (capacity C I hc)).trans ?_
  unfold softCap cap
  split_ifs <;> omega

private lemma fibre_soft (hp : p ≠ 0) (ht : RowIdentity p α B C)
    (hc : ∀ I, dim (onSlots C I ⊓ plane p) ≤ softCap I.card) {v : Vec} (hv : v ≠ 0) :
    (fibre α v).card ≤ 7 + dim (onSlots B (fibre α v)) + softCap (fibre α v).card :=
  (fibre_bound hp hv ht).trans (Nat.add_le_add_left (hc _) _)

/-- Local distance eight suffices for the first code since the fibre subcode is pure. -/
theorem soft_fibre_sizes (hp : p ≠ 0) (ht : RowIdentity p α B C) (hb : pureEight B)
    (hc : ∀ I, dim (onSlots C I ⊓ plane p) ≤ softCap I.card) {v : Vec} (hv : v ≠ 0) :
    (fibre α v).card ≤ 9 ∨ (fibre α v).card = 15 ∨ (fibre α v).card = 16 := by
  have hlo := fibre_soft hp ht hc hv
  have hu := fibre_pure hp hv ht
  have hcap := capacity_on B (onSlots B (fibre α v)) (fibre α v)
    (fun Y hY => hb v Y (hu hY)) le_rfl
  have hd : dim (onSlots B (fibre α v)) ≤ dim (pure v) := Submodule.finrank_mono hu
  rw [pure_dim hv] at hd
  unfold softCap at hlo
  unfold cap at hlo hcap
  split_ifs at hlo hcap <;> omega

/-- The distance bounds and the four-dimensional pure line leave two large fibre sizes. -/
theorem fibre_sizes (hp : p ≠ 0) (ht : RowIdentity p α B C)
    (hb : distance8 B) (hc : distance8 C) {v : Vec} (hv : v ≠ 0) :
    (fibre α v).card ≤ 9 ∨ (fibre α v).card = 15 ∨ (fibre α v).card = 16 :=
  soft_fibre_sizes hp ht (pureEight_of_distance8 hb) (soft_of_distance8 hc) hv

private lemma silent_eight (hp : p ≠ 0) (ht : RowIdentity p α B C)
    (hc : ∀ I, dim (onSlots C I ⊓ plane p) ≤ softCap I.card) : (fibre α 0).card ≤ 8 := by
  have h := fibre_bound_any (v := 0) hp ht
  rw [onSlots_silent hp ht, show dim (⊥ : Submodule K Rect) = 0 from finrank_bot K Rect,
    add_zero] at h
  have hcap := hc (fibre α 0)
  unfold softCap cap at hcap
  split_ifs at hcap <;> omega

private lemma nine_word_of_soft (hp : p ≠ 0) (ht : RowIdentity p α B C)
    (hc : ∀ I, dim (onSlots C I ⊓ plane p) ≤ softCap I.card)
    {v : Vec} (hv : v ≠ 0) (hn : (fibre α v).card = 9) :
    ∃ Y ∈ onSlots B (fibre α v), Y ≠ 0 := by
  have h := fibre_soft hp ht hc hv
  rw [hn, show softCap 9 = 1 by decide] at h
  apply (Submodule.ne_bot_iff _).mp
  intro he
  rw [he, dim, finrank_bot] at h
  omega

/-- A fibre of size nine supports a nonzero word of the first code. -/
theorem fibre_nine_word (hp : p ≠ 0) (ht : RowIdentity p α B C)
    (hc : distance8 C) {v : Vec} (hv : v ≠ 0) (hn : (fibre α v).card = 9) :
    ∃ Y ∈ onSlots B (fibre α v), Y ≠ 0 :=
  nine_word_of_soft hp ht (soft_of_distance8 hc) hv hn

private def nines (α : Row) := directions.filter fun v => (fibre α v).card = 9

private def misses (α : Row) (w : Word) : Slots := fibre α 0 \ hits w

private lemma at_most_one_miss {v : Vec} (hv : v ∈ nines α)
    {Y : Rect} (hy : Y ∈ onSlots B (fibre α v)) (hwt : 8 ≤ wt (B Y)) :
    (misses α (B Y)).card ≤ 1 := by
  have hsub : hits (B Y) ⊆ fibre α v := by
    intro i hi
    by_contra hn
    exact (Finset.mem_filter.mp hi).2 (hy i hn)
  have hle : misses α (B Y) ⊆ fibre α v \ hits (B Y) :=
    Finset.sdiff_subset_sdiff (silent_subset α v) (Finset.Subset.refl _)
  have hcard := Finset.card_le_card hle
  have hsplit := Finset.card_sdiff_add_card_eq_card hsub
  unfold wt at hwt
  have hn := (Finset.mem_filter.mp hv).2
  omega

/-- The difference of two words on distinct size-nine fibres is supported
on their two groups and the silent slots missed by at least one word. -/
private lemma pair_misses (hp : p ≠ 0) (ht : RowIdentity p α B C)
    {d : ℕ} (hd : ∀ Y ≠ 0, d ≤ wt (B Y))
    {v w : Vec} (hv : v ∈ nines α) (hw : w ∈ nines α) (hne : v ≠ w)
    {Y Z : Rect} (hy : Y ∈ onSlots B (fibre α v)) (hy0 : Y ≠ 0)
    (hz : Z ∈ onSlots B (fibre α w)) :
    d + 2 * (fibre α 0).card ≤ 18 + (misses α (B Y) ∪ misses α (B Z)).card := by
  have hdiff : Y ≠ Z := by
    rintro rfl
    have hs : Y ∈ onSlots B (fibre α 0) := by
      intro i hi
      by_cases he : α i = v
      · apply hz i
        simpa [fibre, he, hne] using hi
      · apply hy i
        simpa [fibre, he] using hi
    rw [onSlots_silent hp ht] at hs
    exact hy0 hs
  let M := misses α (B Y) ∪ misses α (B Z)
  have hsub : hits (B (Y - Z)) ⊆ (groupSlots α v ∪ groupSlots α w) ∪ M := by
    intro i hi
    by_contra hn
    simp only [Finset.mem_union, groupSlots, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or] at hn
    have he : B Y i = B Z i := by
      by_cases hs : α i = 0
      · have hnz : B Y i ≠ 0 ∧ B Z i ≠ 0 := by
          simpa [M, misses, fibre, hits, hs] using hn.2
        have hbit : ∀ b : K, b ≠ 0 → b = 1 := by decide
        rw [hbit _ hnz.1, hbit _ hnz.2]
      · rw [hy i (by simp [fibre, hs, hn.1.1]), hz i (by simp [fibre, hs, hn.1.2])]
    exact (Finset.mem_filter.mp hi).2 (by simp [he])
  have hwt : d ≤ (hits (B (Y - Z))).card := hd _ (sub_ne_zero.mpr hdiff)
  have hsize := Finset.card_le_card hsub
  have h₁ := Finset.card_union_le (groupSlots α v ∪ groupSlots α w) M
  have h₂ := Finset.card_union_le (groupSlots α v) (groupSlots α w)
  have split (u : Vec) (hu : u ∈ nines α) :
      (fibre α 0).card + (groupSlots α u).card = 9 := by
    obtain ⟨hu, hu9⟩ := Finset.mem_filter.mp hu
    rw [← card_fibre (Finset.mem_erase.mp hu).1, hu9]
  have := split v hv
  have := split w hw
  change d + 2 * (fibre α 0).card ≤ 18 + M.card
  omega

private lemma nine_misses (hp : p ≠ 0) (ht : RowIdentity p α B C)
    (hb : pureEight B) {d : ℕ} (hd : ∀ Y ≠ 0, d ≤ wt (B Y))
    (hc : ∀ I, dim (onSlots C I ⊓ plane p) ≤ softCap I.card) :
    ∃ D : Vec → Slots,
      (∀ v ∈ nines α, D v ⊆ fibre α 0 ∧ (D v).card ≤ 1) ∧
      ∀ v ∈ nines α, ∀ w ∈ nines α, v ≠ w →
        d + 2 * (fibre α 0).card ≤ 18 + (D v ∪ D w).card := by
  have hw (v : Vec) (hv : v ∈ nines α) : ∃ Y ∈ onSlots B (fibre α v), Y ≠ 0 := by
    obtain ⟨hv, hv9⟩ := Finset.mem_filter.mp hv
    exact nine_word_of_soft hp ht hc (Finset.mem_erase.mp hv).1 hv9
  choose! Y hY hY0 using hw
  refine ⟨fun v => misses α (B (Y v)), ?_, ?_⟩
  · intro v hv
    have hv0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1
    have hwt := hb v _ (fibre_pure hp hv0 ht (hY v hv)) (hY0 v hv)
    exact ⟨Finset.sdiff_subset, at_most_one_miss hv (hY v hv) hwt⟩
  · exact fun v hv w hw hne => pair_misses hp ht hd hv hw hne (hY v hv) (hY0 v hv) (hY w hw)

/-- Eight silent slots would leave nineteen positions to fill with groups
of size seven or eight and at most one singleton. -/
theorem soft_seven (hp : p ≠ 0) (ht : RowIdentity p α B C)
    (hb : pureEight B) (h6 : distance6 B)
    (hc : ∀ I, dim (onSlots C I ⊓ plane p) ≤ softCap I.card) :
    (fibre α 0).card ≤ 7 := by
  have h8 := silent_eight hp ht hc
  by_contra! hm
  have few : (nines α).card ≤ 1 := by
    obtain ⟨D, hD, hpair⟩ := nine_misses hp ht hb h6 hc
    rw [Finset.card_le_one]
    intro v hv w hw
    by_contra hne
    have := hpair v hv w hw hne
    have := (hD v hv).2
    have := (hD w hw).2
    have := Finset.card_union_le (D v) (D w)
    omega
  let big := directions.filter fun v => 15 ≤ (fibre α v).card
  have lower (v : Vec) (hv : v ∈ directions) :
      (if 15 ≤ (fibre α v).card then 7 else 0) ≤ (groupSlots α v).card := by
    have := card_fibre (α := α) (Finset.mem_erase.mp hv).1
    split_ifs <;> omega
  have upper (v : Vec) (hv : v ∈ directions) :
      (groupSlots α v).card ≤ (if 15 ≤ (fibre α v).card then 8 else 0) +
        (if (fibre α v).card = 9 then 1 else 0) := by
    have hv0 := (Finset.mem_erase.mp hv).1
    have := card_fibre (α := α) hv0
    have := soft_fibre_sizes hp ht hb hc hv0
    split_ifs <;> omega
  have hlo := Finset.sum_le_sum lower
  have hhi := Finset.sum_le_sum upper
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, Nat.cast_id, mul_one] at hlo hhi
  change big.card * 7 ≤ ∑ v ∈ directions, (groupSlots α v).card at hlo
  change (∑ v ∈ directions, (groupSlots α v).card) ≤ big.card * 8 + (nines α).card at hhi
  have := total_groups α
  omega

/-- Under the distance-eight bounds, at most seven slots are silent. -/
theorem silent_seven (hp : p ≠ 0) (ht : RowIdentity p α B C)
    (hb : distance8 B) (hc : distance8 C) : (fibre α 0).card ≤ 7 :=
  soft_seven hp ht (pureEight_of_distance8 hb) (fun Y hY => le_trans (by decide) (hb Y hY))
    (soft_of_distance8 hc)

/-- Each silent slot is counted in all seven nonzero fibres. -/
theorem at_most_six (hf : ∀ v ≠ 0, (fibre α v).card ≤ 9) :
    (fibre α 0).card ≤ 6 := by
  have upper (v : Vec) (hv : v ∈ directions) :
      (fibre α 0).card + (groupSlots α v).card ≤ 9 := by
    have hv0 := (Finset.mem_erase.mp hv).1
    rw [← card_fibre hv0]
    exact hf v hv0
  have hhi := Finset.sum_le_sum upper
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
    card_directions] at hhi
  have htotal := total_groups α
  omega

private lemma groups_six (hf : ∀ v ≠ 0, (fibre α v).card ≤ 9)
    (hm : (fibre α 0).card = 6) : ∀ v ∈ directions, (groupSlots α v).card = 3 := by
  have upper (v : Vec) (hv : v ∈ directions) : (groupSlots α v).card ≤ 3 := by
    have hv0 := (Finset.mem_erase.mp hv).1
    have h := hf v hv0
    rw [card_fibre hv0, hm] at h
    omega
  apply (Finset.sum_eq_sum_iff_of_le upper).mp
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, card_directions]
  have := total_groups α
  omega

private lemma four_contributors : ∀ x : Vec, x ≠ 0 →
    (Finset.univ.filter fun v : Vec => dotProduct v x ≠ 0).card = 4 := by
  decide +kernel

/-- With six silent slots all seven groups have size three. Every nonzero
test vector selects four of them. -/
theorem balanced_six (hf : ∀ v ≠ 0, (fibre α v).card ≤ 9)
    (hm : (fibre α 0).card = 6) (x : Vec) (hx : x ≠ 0) : wt (response α x) = 12 := by
  let T := Finset.univ.filter fun v : Vec => dotProduct v x ≠ 0
  have hsub : T ⊆ directions := by
    intro v hv
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp [T] at hv
    simp [directions, hv0]
  have hsum : wt (response α x) = ∑ v ∈ T, (groupSlots α v).card := by
    unfold groupSlots
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp [wt, hits, response, T]
  rw [hsum, Finset.sum_const_nat (fun v hv => groups_six hf hm v (hsub hv)),
    show T.card = 4 from four_contributors x hx]

/-- With only small fibres, six silent slots would force all seven fibres
to have size nine. Their missed silent slots would be seven distinct singletons. -/
theorem silent_five (hp : p ≠ 0) (ht : RowIdentity p α B C)
    (hb : distance8 B) (hc : distance8 C)
    (hf : ∀ v ≠ 0, (fibre α v).card ≤ 9) : (fibre α 0).card ≤ 5 := by
  have h6 := at_most_six hf
  by_contra! h5
  have hm : (fibre α 0).card = 6 := by omega
  have hall : nines α = directions := by
    apply Finset.filter_eq_self.mpr
    intro v hv
    rw [card_fibre (Finset.mem_erase.mp hv).1, hm, groups_six hf hm v hv]
  have hcount : (nines α).card = 7 := by rw [hall, card_directions]
  have hmany : 1 < (nines α).card := by omega
  obtain ⟨D, hD, hpair⟩ := nine_misses hp ht (pureEight_of_distance8 hb) hb (soft_of_distance8 hc)
  have hmap : Set.MapsTo D (nines α) ((fibre α 0).powersetCard 1) := by
    intro v hv
    refine Finset.mem_powersetCard.mpr ⟨(hD v hv).1, ?_⟩
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne hmany v
    have := hpair v hv w hw hne.symm
    have := (hD v hv).2
    have := (hD w hw).2
    have := Finset.card_union_le (D v) (D w)
    omega
  have hinj : Set.InjOn D (nines α) := by
    intro v hv w hw he
    by_contra hne
    have h := hpair v hv w hw hne
    rw [he, Finset.union_self] at h
    have := (hD w hw).2
    omega
  have hle := Finset.card_le_card_of_injOn D hmap hinj
  rw [Finset.card_powersetCard, Nat.choose_one_right] at hle
  omega

end Lower28
