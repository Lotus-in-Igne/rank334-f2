module
public import Lower28.CubeCuts
public import Lower28.CubeCounts
public import Lower28.Pair
public import Lower28.InnerSilent
public import Lower28.Few

@[expose] public section

open scoped BigOperators
namespace Lower28

private theorem mem_hits {c : Word} {i : Fin 27} : i ∈ hits c ↔ c i ≠ 0 := by
  simp [hits]

private theorem lineMap_ne_zero {u : Vec} {v : Wide} (hu : u ≠ 0) (hv : v ≠ 0) :
    lineMap u v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  intro hz
  exact mul_ne_zero hi hj (congrFun (congrFun hz i) j)

private theorem hits_subset_of_onSlots {C : Code} {S : Slots} {Z : Rect}
    (hZ : Z ∈ onSlots C S) : hits (C Z) ⊆ S := by
  intro i hi
  by_contra hn
  exact (mem_hits.mp hi) (hZ i hn)

private def clearSlot (L : Code) (i : Fin 27) : Code :=
  LinearMap.pi fun j => if j = i then 0 else (LinearMap.proj j).comp L

private theorem clearSlot_apply (L : Code) (i j : Fin 27) (Y : Rect) :
    clearSlot L i Y j = if j = i then 0 else L Y j := by
  by_cases h : j = i <;> simp [clearSlot, h]

private theorem punctured_weight (C : Code) (Y Z : Rect) :
    wt (C Y) + wt (C (Y - Z)) =
      (hits (C Z)).card + 2 * (hits (C Y) \ hits (C Z)).card := by
  have hunion : hits (C Y) ∪ hits (C (Y - Z)) = hits (C Z) ∪ hits (C Y) := by
    ext i
    simp only [Finset.mem_union, mem_hits, map_sub, Pi.sub_apply]
    exact (show ∀ a b : K, (a ≠ 0 ∨ a - b ≠ 0) ↔ b ≠ 0 ∨ a ≠ 0 by decide) _ _
  have hinter : hits (C Y) ∩ hits (C (Y - Z)) = hits (C Y) \ hits (C Z) := by
    ext i
    simp only [Finset.mem_inter, Finset.mem_sdiff, mem_hits, map_sub, Pi.sub_apply, not_not]
    exact (show ∀ a b : K, (a ≠ 0 ∧ a - b ≠ 0) ↔ a ≠ 0 ∧ b = 0 by decide) _ _
  have h := Finset.card_union_add_card_inter (hits (C Y)) (hits (C (Y - Z)))
  rw [hunion, hinter] at h
  have hsplit := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_union_left : hits (C Z) ⊆ hits (C Z) ∪ hits (C Y))
  rw [Finset.union_sdiff_left] at hsplit
  unfold wt
  omega

/-- Keep the width pivots when the active set is enlarged by a few sites.
Puncturing on the minimum word and its translate bounds the exterior weight. -/
private theorem short_support {C : Code} {d : ℕ} (hmin : ∀ Z ≠ 0, d ≤ wt (C Z))
    {Z : Rect} {S : Slots} (hZ : 0 < wt (C Z))
    (hsize : wt (C Z) + 2 * (S \ hits (C Z)).card < 2 * d) :
    dim (onSlots C S) ≤ 1 := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hZ
  have h := dim_le_card_add C {i} (onSlots C S) ⊥ (by
    intro Y hY hy
    change Y = 0
    by_contra hn
    have hne : Y - Z ≠ 0 := by
      intro he
      exact (mem_hits.mp hi) (sub_eq_zero.mp he ▸ hy i (by simp))
    have hsub : hits (C Y) \ hits (C Z) ⊆ S \ hits (C Z) := by
      intro j hj
      obtain ⟨hy, hz⟩ := Finset.mem_sdiff.mp hj
      exact Finset.mem_sdiff.mpr ⟨hits_subset_of_onSlots hY hy, hz⟩
    have hc := Finset.card_le_card hsub
    have hw := punctured_weight C Y Z
    have h₁ := hmin Y hn
    have h₂ := hmin (Y - Z) hne
    change (hits (C Z)).card + 2 * _ < _ at hsize
    omega)
  simpa only [Finset.card_singleton, dim, finrank_bot, add_zero] using h

private theorem shorten_width {A : Labels} {B C : Code} (ht : Identities A B C)
    {v : Wide} (hv : v ≠ 0) {S : Slots} {V : Submodule K Rect}
    (hV : V ≤ colCut v) (hkill : V ≤ onSlots B Sᶜ)
    (hs : dim (onSlots C S ⊓ colSpace v) ≤ 1) :
    ∃ (J : Slots) (C' : Code), Minor A B C' J ⊤ V ∧ J.card + S.card ≤ 25 := by
  obtain ⟨J, C', hm, hc⟩ := substitute ht S ⊤ V (colSpace v) (.inr hkill)
    (fun X _ _ hY _ hZ => tensor_colCut (hV hY) hZ X)
  rw [dim_colSpace hv] at hc
  exact ⟨J, C', hm, by omega⟩

/-- At weight four or five, all active square factors lie on the test's
row direction and all active rectangular evaluations are independent. -/
theorem light_pure_kernels {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) {u : Vec} {v : Wide}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : wt (C (lineMap u v)) ≤ 5) :
    let I := hits (C (lineMap u v))
    aCut A I = rowCut u ∧ onSlots B Iᶜ ≤ colCut v ∧
      dim (onSlots B Iᶜ) + I.card = 12 := by
  let Z := lineMap u v
  let I := hits (C Z)
  let V := onSlots B Iᶜ
  have hmin (Y : Rect) (hY : Y ≠ 0) : 4 ≤ wt (C Y) :=
    wt_four ht (line_one_of_cube ht cube) hY
  have h4 := hmin Z (lineMap_ne_zero hu hv)
  change wt (C Z) ≤ 5 at hw
  obtain ⟨ha, hb, hsum⟩ := pure_subrank ht hu hv
  have hshort := short_support (S := I) hmin (show 0 < wt (C Z) by omega)
    (by change I.card + 2 * (I \ I).card < 8; simp only [Finset.sdiff_self, Finset.card_empty,
      Nat.mul_zero, Nat.add_zero]; exact lt_of_le_of_lt hw (by decide))
  obtain ⟨J, C', hm, hJ⟩ := shorten_width (S := I) (V := V) ht hv hb le_rfl
    ((Submodule.finrank_mono inf_le_left).trans hshort)
  have hc : 9 ≤ dim V → 23 ≤ J.card := cube_full cube hv hb hm
  have hp : 8 ≤ dim V → 21 ≤ J.card := cube_point point hv hb hm
  change 4 ≤ I.card at h4
  change I.card ≤ 5 at hw
  have hV : dim V + I.card ≤ 12 := by
    by_contra! h
    by_cases hI : I.card = 4
    · have := hc (by omega)
      omega
    · have := hp (by omega)
      omega
  have hlo := erase_bound B I
  change 12 ≤ I.card + dim V at hlo
  change 18 ≤ I.card + Module.finrank K (aCut A I) + dim V at hsum
  change aCut A I = rowCut u ∧ V ≤ colCut v ∧ dim V + I.card = 12
  refine ⟨Submodule.eq_of_le_of_finrank_le ha ?_, hb, by omega⟩
  rw [dim_rowCut hu]
  omega

/-- Each active square factor has the specified left direction. -/
theorem light_pure_labels {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) {u : Vec} {v : Wide}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : wt (C (lineMap u v)) ≤ 5) {i : Fin 27}
    (hi : i ∈ hits (C (lineMap u v))) : ∃ x : Vec, A i = fun j k => u j * x k := by
  obtain ⟨he, _, _⟩ := light_pure_kernels ht cube point hu hv hw
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hu
  have hp₁ : u p = 1 := (eq_zero_or_one_of_sq_eq_self (ZMod.pow_card (u p))).resolve_left hp
  refine ⟨A i p, ?_⟩
  funext j k
  let q : Vec := Pi.single j 1 - u j • Pi.single p 1
  have hq : dotProduct u q = 0 := by simp [q, hp₁]
  let X : Square := fun r s => if s = k then q r else 0
  have hX : X ∈ rowCut u := by
    intro t
    by_cases h : t = k
    · simpa [X, h, dotProduct] using hq
    · simp [X, h]
  have hzero : squarePair (A i) X = 0 := (he.symm ▸ hX) i hi
  have hpair : dotProduct (fun r => A i r k) q = 0 := by
    simpa [X, squarePair, dotProduct, mul_ite] using hzero
  exact sub_eq_zero.mp (by simpa [q] using hpair)

/-- Equality of the active right rank also rules out invisible active
square factors. Clearing the right coordinate of a zero square factor
would drop that rank by one while preserving the formula. -/
theorem light_pure_nonzero {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) {u : Vec} {v : Wide}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : wt (C (lineMap u v)) ≤ 5) {i : Fin 27}
    (hi : i ∈ hits (C (lineMap u v))) : A i ≠ 0 := by
  let I := hits (C (lineMap u v))
  intro ha
  let B' := clearSlot B i
  have ht' : Identities A B' C := by
    intro p x Y Z
    rw [← ht p x Y Z]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst j
      have hz : project A p i = 0 := by ext k; simp [project, ha]
      simp [B', clearSlot_apply, response, hz]
    · simp [B', clearSlot_apply, h]
  obtain ⟨_, _, hd⟩ := light_pure_kernels ht' cube point hu hv hw
  change dim (onSlots B' Iᶜ) + I.card = 12 at hd
  have hle : onSlots B' (I.erase i)ᶜ ≤ onSlots B' Iᶜ := by
    intro Y hY j hj
    by_cases h : j = i
    · simp [B', clearSlot_apply, h]
    · exact hY j (Finset.notMem_compl.mpr (Finset.mem_erase.mpr ⟨h, Finset.notMem_compl.mp hj⟩))
  have hmono : dim (onSlots B' (I.erase i)ᶜ) ≤ dim (onSlots B' Iᶜ) := Submodule.finrank_mono hle
  have hlo := erase_bound B' (I.erase i)
  have hcard := Finset.card_erase_add_one (show i ∈ I from hi)
  omega

private def addSlot (L : Code) (i j : Fin 27) : Code :=
  L + ((LinearMap.proj j).comp L).smulRight (Pi.single i 1)

private theorem addSlot_apply (L : Code) (i j k : Fin 27) (Y : Rect) :
    addSlot L i j Y k = if k = i then L Y k + L Y j else L Y k := by
  by_cases h : k = i <;> simp [addSlot, h]

/-- A pair of equal active square labels can exchange rectangular
coordinates to reduce the chosen contraction by one. -/
theorem reduce_light_repeat {A : Labels} {B C : Code} (ht : Identities A B C)
    {Z : Rect} {i j : Fin 27} (hne : i ≠ j) (ha : A i = A j)
    (hi : i ∈ hits (C Z)) (hj : j ∈ hits (C Z)) :
    ∃ B' C' : Code, Identities A B' C' ∧ wt (C' Z) + 1 = wt (C Z) := by
  let B' := addSlot B i j
  let C' := addSlot C j i
  refine ⟨B', C', ?_, ?_⟩
  · intro p x Y W
    let g (k : Fin 27) := response (project A p) x k * B Y k * C W k
    let g' (k : Fin 27) := response (project A p) x k * B' Y k * C' W k
    let P : Slots := {i, j}
    have hP : P ⊆ Finset.univ := Finset.subset_univ _
    have hrest : (∑ k ∈ Finset.univ \ P, g' k) = ∑ k ∈ Finset.univ \ P, g k := by
      apply Finset.sum_congr rfl
      intro k hk
      have he : k ∉ P := (Finset.mem_sdiff.mp hk).2
      have hi' : k ≠ i := fun h => he (by simp [P, h])
      have hj' : k ≠ j := fun h => he (by simp [P, h])
      simp [g', g, B', C', addSlot_apply, hi', hj']
    have he : response (project A p) x i = response (project A p) x j := by
      change dotProduct (fun k => ∑ r, p r * A i r k) x =
        dotProduct (fun k => ∑ r, p r * A j r k) x
      rw [ha]
    have hpair : (∑ k ∈ P, g' k) = ∑ k ∈ P, g k := by
      have hi' : i ∉ ({j} : Slots) := by simpa using hne
      simp [P, Finset.sum_insert hi', g, g', B', C', addSlot_apply, hne, hne.symm, he]
      let a := response (project A p) x j
      calc
        _ = a * B Y i * C W i + a * B Y j * C W j +
            (a * B Y j * C W i + a * B Y j * C W i) := by change a * _ * _ + a * _ * _ = _; ring
        _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
    change (∑ k, g' k) = _
    calc
      _ = (∑ k ∈ Finset.univ \ P, g' k) + ∑ k ∈ P, g' k := (Finset.sum_sdiff hP).symm
      _ = (∑ k ∈ Finset.univ \ P, g k) + ∑ k ∈ P, g k := by rw [hrest, hpair]
      _ = _ := (Finset.sum_sdiff hP).trans (ht p x Y W)
  · have hone : ∀ a : K, a ≠ 0 → a = 1 := by decide
    have hh : hits (C' Z) = (hits (C Z)).erase j := by
      ext k
      by_cases hk : k = j
      · subst k
        simp [C', addSlot_apply, mem_hits, hone _ (mem_hits.mp hi), hone _ (mem_hits.mp hj),
          CharTwo.add_self_eq_zero]
      · simp [C', addSlot_apply, mem_hits, hk]
    unfold wt
    rw [hh]
    exact Finset.card_erase_add_one hj

/-- The weight-four equality case has four distinct square labels. -/
theorem weight_four_square_injective {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) {Z : Rect} (hZ : Z ≠ 0) (hw : wt (C Z) = 4) :
    Set.InjOn A (↑(hits (C Z)) : Set (Fin 27)) := by
  intro i hi j hj he
  by_contra hne
  obtain ⟨B', C', ht', h'⟩ := reduce_light_repeat ht hne he hi hj
  have := wt_four ht' (line_one_of_cube ht' cube) hZ
  omega

private theorem same_left_direction {u p x y : Vec} (hu : u ≠ 0)
    (hx : x ≠ 0) (he : (fun j k => u j * x k) = (fun j k => p j * y k)) : u = p := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  have hk₁ : x k = 1 := (eq_zero_or_one_of_sq_eq_self (ZMod.pow_card (x k))).resolve_left hk
  have hy : y k ≠ 0 := by
    intro h
    apply hu
    funext j
    simpa [hk₁, h] using congrFun (congrFun he j) k
  have hk₂ : y k = 1 := (eq_zero_or_one_of_sq_eq_self (ZMod.pow_card (y k))).resolve_left hy
  funext j
  simpa [hk₁, hk₂] using congrFun (congrFun he j) k

/-- Light words in different spatial directions of the same rectangular
code have disjoint supports. The transpose identity gives the other code. -/
theorem light_pure_disjoint {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) {u p : Vec} {v w : Wide}
    (hu : u ≠ 0) (hp : p ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hne : u ≠ p)
    (h₁ : wt (C (lineMap u v)) ≤ 5) (h₂ : wt (C (lineMap p w)) ≤ 5) :
    Disjoint (hits (C (lineMap u v))) (hits (C (lineMap p w))) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨x, hx⟩ := light_pure_labels ht cube point hu hv h₁ hi
  obtain ⟨y, hy⟩ := light_pure_labels ht cube point hp hw h₂ hj
  have hx₀ : x ≠ 0 := by
    intro h
    apply light_pure_nonzero ht cube point hu hv h₁ hi
    simpa [h] using hx
  exact hne (same_left_direction hu hx₀ (hx.symm.trans hy))

/-- Tests in the two rectangular codes impose the left and right
directions of every square factor in their common support. -/
theorem light_cross_square {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) {u p : Vec} {v w : Wide}
    (hu : u ≠ 0) (hp : p ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hC : wt (C (lineMap u v)) ≤ 5) (hB : wt (B (lineMap p w)) ≤ 5) {i : Fin 27}
    (hi : i ∈ hits (C (lineMap u v))) (hj : i ∈ hits (B (lineMap p w))) :
    A i = fun r s => u r * p s := by
  obtain ⟨x, hx⟩ := light_pure_labels ht cube point hu hv hC hi
  obtain ⟨y, hy⟩ := light_pure_labels (transpose_identities ht) cube point hp hw hB hj
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hu
  have hr₁ : u r = 1 := (eq_zero_or_one_of_sq_eq_self (ZMod.pow_card (u r))).resolve_left hr
  have hrow (s : Fin 3) : A i r s = p s * y r := congrFun (congrFun hy s) r
  have hA (a b : Fin 3) : A i a b = u a * (p b * y r) := by
    have he : x b = A i r b := by simpa [hr₁] using (congrFun (congrFun hx r) b).symm
    calc
      A i a b = u a * x b := congrFun (congrFun hx a) b
      _ = u a * (p b * y r) := by rw [he, hrow]
  have hyr : y r ≠ 0 := by
    intro hz
    apply light_pure_nonzero ht cube point hu hv hC hi
    funext a b
    simp [hA, hz]
  have hy₁ : y r = 1 := (eq_zero_or_one_of_sq_eq_self (ZMod.pow_card (y r))).resolve_left hyr
  funext a b
  simpa [hy₁] using hA a b

/-- The overlap of the two light supports has the parity of the width
pairing. In particular orthogonal width tests cannot share exactly one site. -/
theorem light_cross_parity {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) {u p : Vec} {v w : Wide}
    (hu : u ≠ 0) (hp : p ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hC : wt (C (lineMap u v)) ≤ 5) (hB : wt (B (lineMap p w)) ≤ 5) :
    ((hits (C (lineMap u v)) ∩ hits (B (lineMap p w))).card : K) = dotProduct w v := by
  let Y := lineMap p w
  let Z := lineMap u v
  let I := hits (C Z)
  let J := hits (B Y)
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hu
  obtain ⟨s, hs⟩ := Function.ne_iff.mp hp
  have hr₁ : u r = 1 := (eq_zero_or_one_of_sq_eq_self (ZMod.pow_card (u r))).resolve_left hr
  have hs₁ : p s = 1 := (eq_zero_or_one_of_sq_eq_self (ZMod.pow_card (p s))).resolve_left hs
  have h := ht (Pi.single r 1) (Pi.single s 1) Y Z
  have hsum : (∑ i, A i r s * B Y i * C Z i) = dotProduct w v := by
    simpa [response, project, evalRow, dotProduct, Y, Z, lineMap, Pi.single_apply,
      mul_ite, ite_mul, hr₁, hs₁] using h
  have hone : ∀ a : K, a ≠ 0 → a = 1 := by decide
  change ((I ∩ J).card : K) = dotProduct w v
  calc
    _ = ∑ i ∈ I ∩ J, (1 : K) := by simp
    _ = ∑ i ∈ I ∩ J, A i r s * B Y i * C Z i := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hiI, hiJ⟩ := Finset.mem_inter.mp hi
      have ha := congrFun (congrFun (light_cross_square ht cube point hu hp hv hw hC hB hiI hiJ) r) s
      simp [ha, hr₁, hs₁, hone _ (mem_hits.mp hiI), hone _ (mem_hits.mp hiJ)]
    _ = ∑ i, A i r s * B Y i * C Z i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      by_cases h' : i ∈ I
      · have hz : B Y i = 0 := by simpa [J, mem_hits, h'] using hi
        rw [hz, mul_zero, zero_mul]
      · have hz : C Z i = 0 := by simpa [I, mem_hits] using h'
        rw [hz, mul_zero]
    _ = _ := hsum

/-- With a weight-four word, the width pairing specifies the entire
intersection count of light words in opposite codes. -/
theorem light_cross_card_of_four {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) {u p : Vec} {v w : Wide}
    (hu : u ≠ 0) (hp : p ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hC : wt (C (lineMap u v)) = 4) (hB : wt (B (lineMap p w)) ≤ 5) :
    (hits (C (lineMap u v)) ∩ hits (B (lineMap p w))).card =
      if dotProduct w v = 0 then 0 else 1 := by
  let S := hits (C (lineMap u v)) ∩ hits (B (lineMap p w))
  have hc : wt (C (lineMap u v)) ≤ 5 := hC.le.trans (by decide)
  have hinj := weight_four_square_injective ht cube (lineMap_ne_zero hu hv) hC
  have hcard : S.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hi
    obtain ⟨h₃, h₄⟩ := Finset.mem_inter.mp hj
    have ha := light_cross_square ht cube point hu hp hv hw hc hB h₁ h₂
    have hb := light_cross_square ht cube point hu hp hv hw hc hB h₃ h₄
    exact hinj h₁ h₃ (ha.trans hb.symm))
  have hpar : (S.card : K) = dotProduct w v := light_cross_parity ht cube point hu hp hv hw hc hB
  change S.card = _
  rcases (show S.card = 0 ∨ S.card = 1 by omega) with h | h
  · have hp₀ : dotProduct w v = 0 := by simpa [h] using hpar.symm
    simp [h, hp₀]
  · have hp₁ : dotProduct w v = 1 := by simpa [h] using hpar.symm
    simp [h, hp₁]

/-- Puncturing the width code on a weight-four or weight-five word leaves
distance at least four in the two remaining width-test dimensions. -/
theorem light_pure_width_exterior {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) {u p : Vec} {v : Wide}
    (hu : u ≠ 0) (hp : p ≠ 0) (hv : v ≠ 0) (hne : u ≠ p)
    (hw : wt (C (lineMap u v)) ≤ 5) :
    4 ≤ (hits (C (lineMap p v)) \ hits (C (lineMap u v))).card := by
  let I := hits (C (lineMap u v))
  let Y := lineMap p v
  let Z := lineMap u v
  have hsub : Y - Z = lineMap (p - u) v := by
    ext j k
    change p j * v k - u j * v k = (p j - u j) * v k
    exact (sub_mul _ _ _).symm
  have hmin (X : Rect) (hX : X ≠ 0) : 4 ≤ wt (C X) :=
    wt_four ht (line_one_of_cube ht cube) hX
  have hy := hmin Y (lineMap_ne_zero hp hv)
  have hpy : p - u ≠ 0 := sub_ne_zero.mpr hne.symm
  have hdiff := hmin (Y - Z) (hsub.symm ▸ lineMap_ne_zero hpy hv)
  have hne' : u ≠ p - u := by
    intro h
    apply hp
    have he := congrArg (· + u) h
    simpa [← two_smul K u, show (2 : K) = 0 by decide] using he.symm
  have hsum := punctured_weight C Y Z
  change I.card ≤ 5 at hw
  change 4 ≤ (hits (C Y) \ I).card
  by_contra! hn
  have hout : hits (C (Y - Z)) \ I = hits (C Y) \ I := by
    ext i
    change i ∈ hits (C (Y - Z)) \ hits (C Z) ↔ i ∈ hits (C Y) \ hits (C Z)
    simp only [Finset.mem_sdiff, mem_hits, map_sub, Pi.sub_apply, not_not]
    by_cases h : C Z i = 0 <;> simp [h]
  have forbid {X : Rect} (hX : 4 ≤ wt (C X)) (hExt : (hits (C X) \ I).card < 4)
      (hDis : Disjoint I (hits (C X))) : False := by
    have he : hits (C X) \ I = hits (C X) := Finset.sdiff_eq_self_of_disjoint hDis.symm
    rw [he] at hExt
    exact (not_lt_of_ge hX) hExt
  have huB : wt (C (lineMap u v)) ≤ 5 := hw
  by_cases hY : wt (C Y) ≤ 5
  · exact forbid hy hn (light_pure_disjoint ht cube point hu hp hv hv hne huB hY)
  · change wt (C Y) + wt (C (Y - Z)) = I.card + 2 * (hits (C Y) \ I).card at hsum
    have hh : wt (C (Y - Z)) ≤ 5 := by omega
    have hExt : (hits (C (Y - Z)) \ I).card < 4 := by rw [hout]; exact hn
    exact forbid hdiff hExt (by
      rw [hsub]
      exact light_pure_disjoint ht cube point hu hpy hv hv hne' huB (hsub ▸ hh))

private theorem light_width_short_space {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) {u : Vec} {v : Wide}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : wt (C (lineMap u v)) ≤ 5) {S : Slots}
    (hs : (S \ hits (C (lineMap u v))).card < 4) :
    dim (onSlots C S ⊓ colSpace v) ≤ 1 := by
  let I := hits (C (lineMap u v))
  have hpos : 0 < I.card := lt_of_lt_of_le (by decide) (wt_ge_three ht (lineMap_ne_zero hu hv))
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  have h := dim_le_card_add C {i} (onSlots C S ⊓ colSpace v) ⊥ (by
    intro Z hZ hz
    obtain ⟨p, rfl⟩ := hZ.2
    change lineMap p v = 0
    by_cases hp : p = 0
    · ext j k
      simp [hp, lineMap]
    have hne : u ≠ p := fun he => (mem_hits.mp hi) (he.symm ▸ hz i (by simp))
    have hlo := light_pure_width_exterior ht cube point hu hp hv hne hw
    have hhi := Finset.card_le_card (show hits (C (lineMap p v)) \ I ⊆ S \ I from by
      intro j hj
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hj
      exact Finset.mem_sdiff.mpr ⟨hits_subset_of_onSlots hZ.1 h₁, h₂⟩)
    exact False.elim ((not_lt_of_ge (hlo.trans hhi)) hs))
  simpa only [Finset.card_singleton, dim, finrank_bot, add_zero] using h

private theorem width_plane_count {A : Labels} {B C : Code} (ht : Identities A B C)
    {v : Wide} (e : CubeChart v) {S : Slots} (hshort : dim (onSlots C S ⊓ colSpace v) ≤ 1)
    {x y : Square} {m : ℕ} (hc : CubeCount x y m)
    (hkill : ∀ Y, squarePair x Y = 0 → squarePair y Y = 0 →
      e.input Y ∈ onSlots B Sᶜ) : m + S.card ≤ 25 := by
  let V := colCut v ⊓ onSlots B Sᶜ
  have hV : V ≤ colCut v := inf_le_left
  obtain ⟨J, C', hm, hJ⟩ := shorten_width ht e.ne_zero hV inf_le_right hshort
  have hW (Y : Square) (hx : squarePair x Y = 0) (hy : squarePair y Y = 0) : Y ∈ e.pullback V := by
    refine ⟨?_, hkill Y hx hy⟩
    rw [← e.range_input]
    exact ⟨Y, rfl⟩
  have hl := cube_minor_of_plane_count hc hW (e.minor hm)
  omega

/-- A weight-four or weight-five contraction keeps both width pivots
after absorbing up to three exterior sites into its cubic plane. -/
theorem light_pure_plane_occupancy {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) {u : Vec} {v : Wide}
    (hu : u ≠ 0) (e : CubeChart v) (hw : wt (C (lineMap u v)) ≤ 5)
    {S : Slots} (hs : (S \ hits (C (lineMap u v))).card < 4)
    {x y : Square} {m : ℕ} (hc : CubeCount x y m)
    (hkill : ∀ Y, squarePair x Y = 0 → squarePair y Y = 0 →
      e.input Y ∈ onSlots B Sᶜ) : m + S.card ≤ 25 :=
  width_plane_count ht e (light_width_short_space ht cube point hu e.ne_zero hw hs) hc hkill

/-- A six-site contraction excludes cubic annihilator planes with
certified rank at least twenty. -/
theorem weight_six_plane_bound {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) {u : Vec} {v : Wide} (e : CubeChart v)
    (hw : wt (C (lineMap u v)) = 6) {x y : Square} {m : ℕ} (hc : CubeCount x y m)
    (hkill : ∀ Y, squarePair x Y = 0 → squarePair y Y = 0 →
      e.input Y ∈ onSlots B (hits (C (lineMap u v)))ᶜ) : m ≤ 19 := by
  let Z := lineMap u v
  let I := hits (C Z)
  have hmin (Y : Rect) (hY : Y ≠ 0) : 4 ≤ wt (C Y) :=
    wt_four ht (line_one_of_cube ht cube) hY
  change I.card = 6 at hw
  have hs := short_support (S := I) hmin (show 0 < wt (C Z) by change 0 < I.card; omega)
    (by change I.card + 2 * (I \ I).card < 8; simp [hw])
  have hm := width_plane_count (S := I) ht e ((Submodule.finrank_mono inf_le_left).trans hs) hc hkill
  omega

private theorem distance_of_pure_min {A : Labels} {B C : Code} (ht : Identities A B C)
    {d : ℕ} (hd : d ≤ 6)
    (hmin : ∀ u, ∀ Z ∈ pure u, Z ≠ 0 → d ≤ wt (C Z)) :
    ∀ Z ≠ 0, d ≤ wt (C Z) := by
  intro Z hz
  by_cases h : ∃ u, Z ∈ pure u
  · obtain ⟨u, hu⟩ := h
    exact hmin u Z hu hz
  · exact hd.trans (wt_ge_six_of_nonpure ht (fun u hu => h ⟨u, hu⟩))

/-- A five-site minimum in the output code, whose active right factors
lie in a width plane, leaves room for at most one exterior factor in that plane. -/
theorem weight_five_width_plane {A : Labels} {B C : Code} (ht : Identities A B C)
    (pair : PairBounds) (hmin : ∀ u, ∀ Z ∈ pure u, Z ≠ 0 → 5 ≤ wt (C Z))
    {u : Vec} {v a b : Wide} (hw : wt (C (lineMap u v)) = 5)
    (hab : LinearIndependent K ![a, b]) {S : Slots} (hI : hits (C (lineMap u v)) ⊆ S)
    (hS : widthPlane a b ≤ onSlots B Sᶜ) : S.card ≤ 6 := by
  let Z := lineMap u v
  let I := hits (C Z)
  change I.card = 5 at hw
  by_contra! hn
  have hcard := Finset.card_sdiff_add_card_eq_card hI
  change (S \ I).card + I.card = S.card at hcard
  obtain ⟨T, hT, h₂⟩ := Finset.exists_subset_card_eq (show 2 ≤ (S \ I).card by omega)
  let U := I ∪ T
  have hd : Disjoint I T :=
    Finset.disjoint_left.mpr (fun i hi hj => (Finset.mem_sdiff.mp (hT hj)).2 hi)
  have hu : U.card = 7 := by rw [Finset.card_union_of_disjoint hd, hw, h₂]
  have he : U \ I = T := by
    rw [Finset.union_sdiff_left]
    exact Finset.sdiff_eq_self_of_disjoint hd.symm
  have hshort := short_support (S := U) (distance_of_pure_min ht (by decide) hmin)
    (show 0 < wt (C Z) by change 0 < I.card; omega)
    (by change I.card + 2 * (U \ I).card < 10; rw [hw, he, h₂]; decide)
  have hUS : U ⊆ S := Finset.union_subset hI (hT.trans Finset.sdiff_subset)
  have hkill : widthPlane a b ≤ onSlots B Uᶜ := fun Y hY i hi =>
    hS hY i (Finset.notMem_compl.mpr (hUS (Finset.notMem_compl.mp hi)))
  exact width_plane_seven_impossible ht pair hab hu hkill hshort

/-- The width shortening of a weight-four contraction attains the
twenty-one-product lower bound for an eight-dimensional cubic input. -/
theorem weight_four_point_formula {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) {u : Vec} {v : Wide}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : wt (C (lineMap u v)) = 4) :
    let V := onSlots B (hits (C (lineMap u v)))ᶜ
    dim V = 8 ∧ V ≤ colCut v ∧
      ∃ (J : Slots) (C' : Code), Minor A B C' J ⊤ V ∧ J.card = 21 := by
  let I := hits (C (lineMap u v))
  let V := onSlots B Iᶜ
  have hw' : wt (C (lineMap u v)) ≤ 5 := hw.le.trans (by decide)
  obtain ⟨_, hV, hdim⟩ := light_pure_kernels ht cube point hu hv hw'
  change dim V + I.card = 12 at hdim
  change I.card = 4 at hw
  have h8 : dim V = 8 := by omega
  have hshort := light_width_short_space ht cube point hu hv hw' (S := I)
    (by change (I \ I).card < 4; simp)
  obtain ⟨J, C', hm, hJ⟩ := shorten_width (V := V) ht hv hV le_rfl hshort
  have hlow := cube_point point hv hV hm h8.ge
  exact ⟨h8, hV, J, C', hm, by omega⟩

/-- At weight four every exterior product relation on the shortened cube
comes from a width test. An independent relation would give a third pivot
and leave twenty products on the cubic point restriction. -/
theorem weight_four_exterior_relations {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) {u : Vec} {v : Wide}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : wt (C (lineMap u v)) = 4) (c : Word)
    (hrel : let I := hits (C (lineMap u v))
      ∀ (X : Square) (Y : Rect), Y ∈ onSlots B Iᶜ →
        ∑ i ∈ Iᶜ, squarePair (A i) X * B Y i * c i = 0) :
    ∃ W ∈ colSpace v, ∀ i ∉ hits (C (lineMap u v)), C W i = c i := by
  let Z := lineMap u v
  let I := hits (C Z)
  let V := onSlots B Iᶜ
  change ∀ X Y, Y ∈ V → ∑ i ∈ Iᶜ, squarePair (A i) X * B Y i * c i = 0 at hrel
  obtain ⟨_, hV, hdim⟩ := light_pure_kernels ht cube point hu hv (hw.le.trans (by decide))
  change dim V + I.card = 12 at hdim
  change I.card = 4 at hw
  change ∃ W ∈ colSpace v, ∀ i ∉ I, C W i = c i
  by_contra hn
  obtain ⟨i, hi, hci⟩ : ∃ i ∉ I, c i ≠ 0 := by
    by_contra! hh
    exact hn ⟨0, (colSpace v).zero_mem, fun j hj => by simp [hh j hj]⟩
  have hbit : ∀ a : K, a ≠ 0 → a = 1 := by decide
  let S := insert i I
  let B' := clearSlot B i
  let D : Code := C - ((LinearMap.proj i).comp C).smulRight c
  have hD (W : Rect) (j : Fin 27) : D W j = C W j - C W i * c j := rfl
  have hDi (W : Rect) : D W i = 0 := by simp [hD, hbit _ hci]
  have hm : Minor A B' D Finset.univ ⊤ V := by
    intro X _ Y hY W
    have hsum : ∑ j, squarePair (A j) X * B Y j * c j = 0 := by
      rw [← Finset.sum_add_sum_compl I, hrel X Y hY, add_zero]
      exact Finset.sum_eq_zero (fun j hj => by rw [hY j (Finset.notMem_compl.mpr hj), mul_zero, zero_mul])
    calc
      _ = ∑ j, squarePair (A j) X * B Y j * D W j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = i
        · simp [hj, hDi]
        · simp [B', clearSlot_apply, hj]
      _ = (∑ j, squarePair (A j) X * B Y j * C W j) -
          (∑ j, squarePair (A j) X * B Y j * c j) * C W i := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [hD]
        ring
      _ = _ := by rw [hsum, zero_mul, sub_zero, minor_of_identities ht X (by simp) Y (by simp) W]
  have hkill : V ≤ onSlots B' Sᶜ := by
    intro Y hY j hj
    by_cases he : j = i
    · simp [B', clearSlot_apply, he]
    · change clearSlot B i Y j = 0
      rw [clearSlot_apply, if_neg he]
      exact hY j (Finset.notMem_compl.mpr
        ((Finset.mem_insert.mp (Finset.notMem_compl.mp hj)).resolve_left he))
  have hsub : onSlots D S ⊓ colSpace v ≤ onSlots C I := by
    intro W hW
    have hzero : C W i = 0 := by
      by_contra hh
      apply hn
      refine ⟨W, hW.2, fun j hj => ?_⟩
      by_cases he : j = i
      · simp [he, hbit _ hh, hbit _ hci]
      · have hz := hW.1 j (by simp [S, he, hj])
        exact sub_eq_zero.mp (by simpa [hD, hbit _ hh] using hz)
    intro j hj
    by_cases he : j = i
    · simpa [he] using hzero
    · simpa [hD, hzero] using hW.1 j (by simp [S, he, hj])
  have hmin (Y : Rect) (hY : Y ≠ 0) : 4 ≤ wt (C Y) :=
    wt_four ht (line_one_of_cube ht cube) hY
  have hshort := short_support (S := I) hmin
    (show 0 < wt (C Z) from by change 0 < I.card; omega)
    (by change I.card + 2 * (I \ I).card < 8; simp [hw])
  obtain ⟨J, C', hm', hJ, _⟩ := substitute_minor_span hm S (colSpace v) (.inr hkill)
    (fun X _ _ hY _ hW => tensor_colCut (hV hY) hW X)
  rw [dim_colSpace hv] at hJ
  have hle : dim (onSlots D S ⊓ colSpace v) ≤ 1 := (Submodule.finrank_mono hsub).trans hshort
  have hp := cube_point point hv hV hm' (by change 8 ≤ dim V; omega)
  have hS : S.card = 5 := by simp [S, Finset.card_insert_of_notMem hi, hw]
  omega

/-- A weight-four support leaves a shortened cube whose first nonzero
exterior relation has weight at least four. -/
theorem weight_four_exterior_no_short_relation {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) {u : Vec} {v : Wide}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : wt (C (lineMap u v)) = 4) (c : Word)
    (hrel : let I := hits (C (lineMap u v))
      ∀ (X : Square) (Y : Rect), Y ∈ onSlots B Iᶜ →
        ∑ i ∈ Iᶜ, squarePair (A i) X * B Y i * c i = 0)
    (hcard : (hits c \ hits (C (lineMap u v))).card < 4) :
    ∀ i ∉ hits (C (lineMap u v)), c i = 0 := by
  obtain ⟨W, ⟨p, rfl⟩, hp⟩ := weight_four_exterior_relations ht cube point hu hv hw c hrel
  let I := hits (C (lineMap u v))
  by_cases he : p = 0
  · have hz : lineMap p v = 0 := by ext j k; simp [lineMap, he]
    intro i hi
    simpa [hz] using (hp i hi).symm
  by_cases hne : u = p
  · intro i hi
    have hz : C (lineMap u v) i = 0 := by simpa [mem_hits] using hi
    exact (hp i hi).symm.trans (hne ▸ hz)
  have hset : hits (C (lineMap p v)) \ I = hits c \ I := by
    ext i
    simp only [Finset.mem_sdiff, mem_hits]
    exact ⟨fun ⟨h, hi⟩ => ⟨hp i hi ▸ h, hi⟩, fun ⟨h, hi⟩ => ⟨(hp i hi).symm ▸ h, hi⟩⟩
  have hlo := light_pure_width_exterior ht cube point hu he hv hne (hw.le.trans (by decide))
  change 4 ≤ (hits (C (lineMap p v)) \ I).card at hlo
  rw [hset] at hlo
  exact False.elim ((not_lt_of_ge hlo) hcard)

/-- At weight four, every exterior right factor is nonzero on the point restriction. -/
theorem weight_four_no_extra_silent {A : Labels} {B C : Code} (ht : Identities A B C)
    (cube : Cube23) (point : CubePoint) {u : Vec} {v : Wide}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : wt (C (lineMap u v)) = 4) :
    let I := hits (C (lineMap u v))
    ∀ i ∉ I, ∃ Y ∈ onSlots B Iᶜ, B Y i ≠ 0 := by
  let I := hits (C (lineMap u v))
  change ∀ i ∉ I, ∃ Y ∈ onSlots B Iᶜ, B Y i ≠ 0
  intro i hi
  by_contra! hn
  let c : Word := Pi.single i 1
  have hrel (X : Square) (Y : Rect) (hY : Y ∈ onSlots B Iᶜ) :
      ∑ j ∈ Iᶜ, squarePair (A j) X * B Y j * c j = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases he : j = i
    · simp [he, hn Y hY]
    · simp [c, Pi.single_eq_of_ne he]
  have hc : hits c = {i} := by
    ext j
    by_cases he : j = i <;> simp [mem_hits, c, he]
  have hcard : (hits c \ I).card < 4 := by
    rw [hc]
    exact (Finset.card_le_card Finset.sdiff_subset).trans_lt (by simp)
  have hz := weight_four_exterior_no_short_relation ht cube point hu hv hw c hrel hcard i hi
  simp [c] at hz

/-- At weight seven, an opposite span of dimension at most five is
impossible on either side once the global pure minimum is at least six. -/
theorem weight_seven_opposite {A : Labels} {B C : Code} (ht : Identities A B C)
    (planes : CubePlanes) (pair : PairBounds) (hB : distance6 B) (hC : distance6 C)
    {u : Vec} {v : Wide} (hv : v ≠ 0) (hw : wt (C (lineMap u v)) = 7) :
    dim (onSlots B (hits (C (lineMap u v)))ᶜ) ≤ 6 := by
  let Z := lineMap u v
  let I := hits (C Z)
  let V := onSlots B Iᶜ
  have hu : u ≠ 0 := by
    intro he
    have hz : lineMap u v = 0 := by ext i j; simp [he, lineMap]
    simp [hz, wt, hits] at hw
  obtain ⟨_, hV, _⟩ := pure_subrank ht hu hv
  by_contra! hn
  change 6 < dim V at hn
  change I.card = 7 at hw
  have hs := short_support (S := I) hC (show 0 < wt (C Z) by change 0 < I.card; omega)
    (by change I.card + 2 * (I \ I).card < 12; simp [hw])
  obtain ⟨J, C', hm, hJ⟩ := shorten_width (S := I) (V := V) ht hv hV le_rfl
    ((Submodule.finrank_mono inf_le_left).trans hs)
  obtain ⟨e⟩ := CubeChart.nonempty hv
  have hd : 7 ≤ Module.finrank K (e.pullback V) :=
    (Nat.succ_le_of_lt hn).trans_eq (e.finrank_pullback (V := V) hV).symm
  have hminor := e.minor hm
  rcases planes _ _ _ J _ hd hminor (by omega) with ⟨w, hw', hblock⟩ | ⟨t, ht', hblock⟩
  · obtain ⟨w', hli, hsub⟩ := colBlock_plane e hw' hblock
    exact (by omega : ¬ I.card ≤ 6) (plane_six ht hC pair w' v hli I hsub)
  · have h₁ := inner_silents ht' pair hblock hd hminor (by omega)
    have h₂ := silent_nine ht' (transpose_identities ht t) hB
    omega

/-- The weight-seven exclusion uses the pure lower bound in both codes
through their full distance-six bounds. -/
theorem weight_seven_opposite_of_pure_min {A : Labels} {B C : Code} (ht : Identities A B C)
    (planes : CubePlanes) (pair : PairBounds)
    (hB : ∀ u, ∀ Z ∈ pure u, Z ≠ 0 → 6 ≤ wt (B Z))
    (hC : ∀ u, ∀ Z ∈ pure u, Z ≠ 0 → 6 ≤ wt (C Z))
    {u : Vec} {v : Wide} (hv : v ≠ 0) (hw : wt (C (lineMap u v)) = 7) :
    dim (onSlots B (hits (C (lineMap u v)))ᶜ) ≤ 6 :=
  weight_seven_opposite ht planes pair (distance_of_pure_min (transpose_identities ht) le_rfl hB)
    (distance_of_pure_min ht le_rfl hC) hv hw

end Lower28
