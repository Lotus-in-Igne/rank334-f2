module
public import Lower28.Reduced
public import Lower28.Weak
public import Lower28.Fibre
public import Lower28.Simplex

@[expose] public section

open scoped BigOperators

namespace Lower28

private theorem as_one {a : K} (ha : a ≠ 0) : a = 1 :=
  (show ∀ b : K, b ≠ 0 → b = 1 by decide) a ha

private theorem eval_line (p u : Vec) (w : Wide) :
    evalRow p (lineMap u w) = dotProduct p u • w := by
  funext j
  change (∑ t, p t * (u t * w j)) = (∑ t, p t * u t) * w j
  rw [Finset.sum_mul]
  simp only [mul_assoc]

/-- The tests on one pure line jointly detect the entire opposite space. -/
private theorem detect_opposite {A : Labels} {B C : Code} (ht : Identities A B C)
    {u : Vec} (hu : u ≠ 0) {Y : Rect}
    (h : ∀ Z ∈ pure u, ∀ i, B Y i = 0 ∨ C Z i = 0) : Y = 0 := by
  obtain ⟨t, ht'⟩ := Function.ne_iff.mp hu
  funext r
  apply dotProduct_eq_zero
  intro w
  have hr : evalRow (Pi.single r 1) Y = Y r := by
    funext j
    exact single_one_dotProduct r (fun k => Y k j)
  have hw : evalRow (Pi.single t 1) (lineMap u w) = w := by
    rw [eval_line, single_one_dotProduct, as_one ht', one_smul]
  rw [← hr, ← hw, ← ht (Pi.single t 1) (Pi.single r 1) Y (lineMap u w)]
  apply Finset.sum_eq_zero
  intro i _
  rcases h (lineMap u w) ⟨w, rfl⟩ i with hB | hC
  · simp [hB]
  · simp [hC]

/-- On the overlap of a B word and a pure C word the reduced labels sum to zero. -/
private theorem reduced_balance {A : Labels} {B C : Code} (ht : Identities A B C)
    {u : Vec} {Z : Rect} (hZ : Z ∈ pure u) (Y : Rect) :
    (∑ i ∈ hits (B Y) ∩ hits (C Z), reduced A u i) = 0 := by
  funext p r
  by_cases hp : dotProduct p u = 0
  · have he : evalRow p Z = 0 := by
      obtain ⟨w, rfl⟩ := hZ
      rw [eval_line, hp, zero_smul]
    have h := ht p (Pi.single r 1) Y Z
    simp only [response, dotProduct_single_one, he, dotProduct_zero] at h
    simp only [Finset.sum_apply, reduced, hp, ↓reduceIte, Pi.zero_apply]
    calc
      _ = ∑ i ∈ hits (B Y) ∩ hits (C Z), project A p i r * B Y i * C Z i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Finset.mem_inter, hits, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [as_one hi.1, as_one hi.2, mul_one, mul_one]
      _ = ∑ i, project A p i r * B Y i * C Z i := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        by_cases hb : B Y i = 0
        · simp [hb]
        have hc : C Z i = 0 := by simpa [hits, hb] using hi
        simp [hc]
      _ = 0 := h
  · simp [Finset.sum_apply, reduced, hp]

private theorem other_hit {A : Labels} {B C : Code} (ht : Identities A B C)
    {u : Vec} {Y Z : Rect} (hZ : Z ∈ pure u) {i : Fin 27}
    (hi : reduced A u i ≠ 0) (hb : B Y i ≠ 0) (hc : C Z i ≠ 0) :
    ∃ j, j ≠ i ∧ B Y j ≠ 0 ∧ C Z j ≠ 0 := by
  by_contra! h
  have he : hits (B Y) ∩ hits (C Z) = {i} := by
    ext j
    simp only [Finset.mem_inter, hits, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hb', hc'⟩
      by_contra hji
      exact hc' (h j hji hb')
    · rintro rfl
      exact ⟨hb, hc⟩
  have hsum := reduced_balance ht hZ Y
  rw [he, Finset.sum_singleton] at hsum
  exact hi hsum

private def dualTests (C : Code) (u : Vec) (P : Slots) : Prop :=
  ∀ j ∈ P, ∃ Z ∈ pure u, C Z j ≠ 0 ∧ ∀ k ∈ P, k ≠ j → C Z k = 0

/-- A minimal detecting subset of the nonzero reduced labels has dual pure tests. -/
private theorem pure_pivots {A : Labels} {C : Code} (hc : pureEight C)
    (hsil : ∀ p ≠ 0, (fibre (project A p) 0).card ≤ 7)
    {u : Vec} (hu : u ≠ 0) {I : Slots} (hi : pure u ≤ onSlots C I) :
    ∃ P : Slots, P ⊆ I ∧ 4 ≤ P.card ∧ (∀ j ∈ P, reduced A u j ≠ 0) ∧ dualTests C u P := by
  let S := I.filter (fun i => reduced A u i ≠ 0)
  let detects (T : Slots) := ∀ Z ∈ pure u, (∀ i ∈ T, C Z i = 0) → Z = 0
  have hS : detects S := by
    intro Z hZ hz
    by_contra hn
    have hsub : hits (C Z) ⊆ Finset.univ.filter (fun i => reduced A u i = 0) := by
      intro i hit
      have hci := (Finset.mem_filter.mp hit).2
      have hiI : i ∈ I := by
        by_contra h
        exact hci (hi hZ i h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra h
      exact hci (hz i (Finset.mem_filter.mpr ⟨hiI, h⟩))
    have hw : wt (C Z) ≤ 7 := (Finset.card_le_card hsub).trans (reduced_zero_le A u hsil)
    have := hc u Z hZ hn
    omega
  obtain ⟨P, hP, hdet, hmin⟩ := exists_minimal_le_of_wellFoundedLT detects S hS
  have hsize := dim_le_card_add C P (pure u) ⊥ (fun Z hZ hz => hdet Z hZ hz)
  rw [pure_dim hu, dim, finrank_bot, add_zero] at hsize
  refine ⟨P, hP.trans (Finset.filter_subset _ _), hsize,
    fun j hj => (Finset.mem_filter.mp (hP hj)).2, ?_⟩
  intro j hj
  have he : ¬ detects (P.erase j) :=
    fun h => Finset.notMem_erase j P (hmin h (Finset.erase_subset j P) hj)
  unfold detects at he
  push Not at he
  obtain ⟨Z, hZ, hz, hn⟩ := he
  refine ⟨Z, hZ, ?_, fun k hk hkj => hz k (Finset.mem_erase.mpr ⟨hkj, hk⟩)⟩
  intro hj0
  apply hn
  apply hdet Z hZ
  rw [← Finset.insert_erase hj, Finset.forall_mem_insert]
  exact ⟨hj0, hz⟩

/-- If the overlap with every pure word avoids the nonpivots, the dual tests
force B to vanish at every pivot as well. -/
private theorem detect_nonpivots {A : Labels} {B C : Code} (ht : Identities A B C)
    {u : Vec} (hu : u ≠ 0) {I P : Slots} (hi : pure u ≤ onSlots C I)
    (hn : ∀ j ∈ P, reduced A u j ≠ 0) (hd : dualTests C u P) {Y : Rect}
    (h : ∀ Z ∈ pure u, ∀ i ∈ I \ P, B Y i = 0 ∨ C Z i = 0) : Y = 0 := by
  apply detect_opposite ht hu
  intro Z hZ j
  by_cases hjI : j ∈ I
  · by_cases hj : j ∈ P
    · left
      by_contra hb
      obtain ⟨W, hW, hwj, hw⟩ := hd j hj
      obtain ⟨k, hkj, hbk, hck⟩ := other_hit ht hW (hn j hj) hb hwj
      have hkI : k ∈ I := by by_contra hk; exact hck (hi hW k hk)
      have hkP : k ∉ P := fun hk => hck (hw k hk hkj)
      exact (h W hW k (Finset.mem_sdiff.mpr ⟨hkI, hkP⟩)).elim hbk hck
    · exact h Z hZ j (Finset.mem_sdiff.mpr ⟨hjI, hj⟩)
  · exact Or.inr (hi hZ j hjI)

/-- In a short support the twelve opposite coordinates off the pivots
form an isomorphism, so each can be isolated. -/
private theorem nonpivot_units {A : Labels} {B C : Code} (ht : Identities A B C)
    {u : Vec} (hu : u ≠ 0) {I P : Slots} (hi : pure u ≤ onSlots C I) (hs : I.card ≤ 16)
    (hP : P ⊆ I) (hsize : 4 ≤ P.card)
    (hn : ∀ j ∈ P, reduced A u j ≠ 0) (hd : dualTests C u P) :
    I.card = 16 ∧ P.card = 4 ∧
      ∀ i ∈ I \ P, ∃ Y : Rect, B Y i ≠ 0 ∧ ∀ k ∈ I \ P, k ≠ i → B Y k = 0 := by
  let R := I \ P
  let f : Rect →ₗ[K] (↥R → K) := (LinearMap.funLeft K K (fun i : ↥R => i.val)).comp B
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro Y hY
    apply detect_nonpivots ht hu hi hn hd
    intro Z hZ i hiR
    exact Or.inl (congrFun hY ⟨i, hiR⟩)
  have hrect : Module.finrank K Rect = 12 := by
    rw [Module.finrank_pi_fintype]
    simp [Wide]
  have hrank : Module.finrank K (↥R → K) = R.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [hrect, hrank] at hle
  have hsplit : R.card + P.card = I.card := Finset.card_sdiff_add_card_eq_card hP
  refine ⟨by omega, by omega, ?_⟩
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).mp hinj
  intro i hiR
  obtain ⟨Y, hY⟩ := hsurj (fun k => if k.val = i then 1 else 0)
  have he (k : Fin 27) (hk : k ∈ R) : B Y k = if k = i then 1 else 0 :=
    congrFun hY ⟨k, hk⟩
  exact ⟨Y, by simp [he i hiR], fun k hk hki => by simp [he k hk, hki]⟩

/-- If a B unit on the nonpivots also hits a pivot, its overlap with that
pivot's dual test consists of exactly these two slots. -/
private theorem unit_label {A : Labels} {B C : Code} (ht : Identities A B C)
    {u : Vec} {I P : Slots} (hi : pure u ≤ onSlots C I) (hd : dualTests C u P)
    {i j : Fin 27} (hj : j ∈ P) (hn : reduced A u j ≠ 0) {Y : Rect}
    (hy : ∀ k ∈ I \ P, k ≠ i → B Y k = 0) (hb : B Y j ≠ 0) :
    reduced A u i = reduced A u j := by
  obtain ⟨W, hW, hwj, hw⟩ := hd j hj
  have unique {k : Fin 27} (hkj : k ≠ j) (hbk : B Y k ≠ 0) (hck : C W k ≠ 0) : k = i := by
    have hkI : k ∈ I := by by_contra hk; exact hck (hi hW k hk)
    have hkP : k ∉ P := fun hk => hck (hw k hk hkj)
    by_contra hki
    exact hbk (hy k (Finset.mem_sdiff.mpr ⟨hkI, hkP⟩) hki)
  obtain ⟨k, hkj, hbk, hck⟩ := other_hit ht hW hn hb hwj
  have hki := unique hkj hbk hck
  subst k
  have he : hits (B Y) ∩ hits (C W) = {i, j} := by
    ext t
    simp only [Finset.mem_inter, hits, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hbt, hct⟩
      by_cases htj : t = j
      · exact Or.inr htj
      · exact Or.inl (unique htj hbt hct)
    · rintro (rfl | rfl)
      · exact ⟨hbk, hck⟩
      · exact ⟨hb, hwj⟩
  have hsum := reduced_balance ht hW Y
  rw [he, Finset.sum_pair hkj] at hsum
  funext p r
  have h : reduced A u i p r + reduced A u j p r = 0 := congrFun (congrFun hsum p) r
  exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)

/-- A short pure line has sixteen active slots and four pivots. Each nonzero
reduced label hit by a pure word occurs on a pivot hit by the same word. -/
theorem short_pivots_pure {A : Labels} {B C : Code} (ht : Identities A B C)
    (hc : pureEight C) (hsil : ∀ p ≠ 0, (fibre (project A p) 0).card ≤ 7)
    {u : Vec} (hu : u ≠ 0) {I : Slots} (hi : pure u ≤ onSlots C I) (hs : I.card ≤ 16) :
    I.card = 16 ∧ ∃ P : Slots, PurePivotCover A C u I P := by
  obtain ⟨P, hPI, hsize, hn, hd⟩ := pure_pivots hc hsil hu hi
  obtain ⟨hI, hP, hunit⟩ := nonpivot_units ht hu hi hs hPI hsize hn hd
  have active (i : Fin 27) (hiI : i ∈ I) : ∃ Z ∈ pure u, C Z i ≠ 0 := by
    by_cases hip : i ∈ P
    · obtain ⟨Z, hZ, hzi, _⟩ := hd i hip
      exact ⟨Z, hZ, hzi⟩
    obtain ⟨Y, hyi, hy⟩ := hunit i (Finset.mem_sdiff.mpr ⟨hiI, hip⟩)
    by_contra! h
    have he : Y = 0 := by
      apply detect_nonpivots ht hu hi hn hd
      intro Z hZ k hk
      by_cases hki : k = i
      · exact Or.inr (hki ▸ h Z hZ)
      · exact Or.inl (hy k hk hki)
    simp [he] at hyi
  have match_pivot {Z : Rect} (hZ : Z ∈ pure u) {i : Fin 27}
      (hzi : C Z i ≠ 0) (hni : reduced A u i ≠ 0) :
      ∃ j ∈ P, C Z j ≠ 0 ∧ reduced A u i = reduced A u j := by
    by_cases hip : i ∈ P
    · exact ⟨i, hip, hzi, rfl⟩
    have hiI : i ∈ I := by by_contra h; exact hzi (hi hZ i h)
    obtain ⟨Y, hyi, hy⟩ := hunit i (Finset.mem_sdiff.mpr ⟨hiI, hip⟩)
    obtain ⟨j, hji, hbj, hcj⟩ := other_hit ht hZ hni hyi hzi
    have hjI : j ∈ I := by by_contra h; exact hcj (hi hZ j h)
    have hj : j ∈ P := by
      by_contra h
      exact hbj (hy j (Finset.mem_sdiff.mpr ⟨hjI, h⟩) hji)
    exact ⟨j, hj, hcj, unit_label ht hi hd hj (hn j hj) hy hbj⟩
  refine ⟨hI, P, hPI, hP, hn, ?_, ?_⟩
  · intro i hiI
    by_cases hni : reduced A u i = 0
    · exact Or.inl hni
    obtain ⟨Z, hZ, hzi⟩ := active i hiI
    obtain ⟨j, hj, _, he⟩ := match_pivot hZ hzi hni
    exact Or.inr ⟨j, hj, he⟩
  · intro Q hQ
    let S := I.filter fun i => reduced A u i = 0 ∨ ∃ j ∈ Q, reduced A u i = reduced A u j
    change Q.card ≤ dim (onSlots C S ⊓ pure u)
    have hdim : dim (pure u) ≤ (P \ Q).card + dim (onSlots C S ⊓ pure u) := by
      apply dim_le_card_add C
      intro Z hZ hz
      refine ⟨?_, hZ⟩
      intro i hiS
      by_contra hzi
      have hiI : i ∈ I := by by_contra h; exact hzi (hi hZ i h)
      apply hiS
      refine Finset.mem_filter.mpr ⟨hiI, ?_⟩
      by_cases hni : reduced A u i = 0
      · exact Or.inl hni
      obtain ⟨j, hj, hzj, he⟩ := match_pivot hZ hzi hni
      have hjQ : j ∈ Q := by
        by_contra h
        exact hzj (hz j (Finset.mem_sdiff.mpr ⟨hj, h⟩))
      exact Or.inr ⟨j, hjQ, he⟩
    rw [pure_dim hu] at hdim
    have hsplit := Finset.card_sdiff_add_card_eq_card hQ
    omega

/-- The unrestricted dimension bound follows by inclusion of the pure subcodes. -/
theorem short_pivots {A : Labels} {B C : Code} (ht : Identities A B C)
    (hc : distance8 C) (hsil : ∀ p ≠ 0, (fibre (project A p) 0).card ≤ 7)
    {u : Vec} (hu : u ≠ 0) {I : Slots} (hi : pure u ≤ onSlots C I) (hs : I.card ≤ 16) :
    I.card = 16 ∧ ∃ P : Slots, PivotCover A C u I P := by
  obtain ⟨hI, P, hPI, hP, hn, hcover, hdim⟩ :=
    short_pivots_pure ht (pureEight_of_distance8 hc) hsil hu hi hs
  refine ⟨hI, P, hPI, hP, hn, hcover, ?_⟩
  intro Q hQ
  exact (hdim Q hQ).trans (Submodule.finrank_mono inf_le_left)

end Lower28
