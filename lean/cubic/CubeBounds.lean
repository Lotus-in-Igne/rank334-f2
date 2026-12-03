module
public import Lower28.SmallRank
public import Lower28
public import Lower28.GlobalLight
public import Point21
public import PlaneCount

public section
open RootSound RT HC
namespace Lower28

theorem archived_cube : Cube23 :=
  R22K.Final.rank_ge_23

theorem archived_point : CubePoint := by
  apply point_of_count
  intro x n a b c eq
  have h := R22KBridge.point21 a b c eq x
  refine h.trans (Finset.card_le_card ?_)
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at hs ⊢
  exact ⟨hs.1, hs.2, hs.1, hs.2⟩

theorem archived_planes : CubePlanes := by
  apply plane_count_of_nonsimple
  intro x y hn n a b c eq
  exact R22KBridge.plane19 HC.rr_all a b c eq x y hn

private theorem marked_plane21 (c : ℕ) (hc : c = 485 ∨ c = 487 ∨ c = 490) :
    RT.Fact (R22KBridge.destination c) 21 := by
  rcases hc with rfl | rfl | rfl
  · exact R22KBridge.classBounds (485, 21) (by decide +kernel) (by decide)
  · exact R22KBridge.classBounds (487, 21) (by decide +kernel) (by decide)
  · exact R22KBridge.classBounds (490, 21) (by decide +kernel) (by decide)

private theorem count_of_marked_plane {x y : Square} {c m : ℕ}
    (hc : c = 479 ∨ c = 484 ∨ c = 485 ∨ c = 486 ∨ c = 487 ∨
      c = 488 ∨ c = 489 ∨ c = 490 ∨ c = 491)
    (hfact : RT.Fact (R22KBridge.destination c) m)
    {t : Bool} {P Q : ℕ} (hP : C3.isGL P = true) (hQ : C3.isGL Q = true)
    (hx : (R22KBridge.destination c).testBit (C3.actN t P Q (encM x)) = true)
    (hy : (R22KBridge.destination c).testBit (C3.actN t P Q (encM y)) = true)
    (hxy : (R22KBridge.destination c).testBit
      (C3.actN t P Q (encM x) ^^^ C3.actN t P Q (encM y)) = true) : CubeCount x y m := by
  intro n a b d heq
  let f (z : Square) := C3.actN t P Q (encM z)
  have hsrc : IsDecomp (fun i => toM3 (encM (a i))) b d := by
    simpa only [toM3_encM] using heq
  obtain ⟨b', d', h'⟩ := C3.isDecomp_actN (t := t) hsrc hP hQ
  have hh := hfact n (fun i => f (a i)) b' d'
    (fun i => C3.actN_lt t P Q (encM (a i))) h'
  have h₀ : (R22KBridge.destination c).testBit (f 0) = true := by
    have hz : encM (0 : Square) = 0 := by decide +kernel
    simp only [f, hz, RT.actN_zero]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have eadd : encM (x + y) = encM x ^^^ encM y := by
    apply C3.toM3_inj (encM_lt _)
      (RootSound.TransBits.xor_lt _ _ (encM_lt x) (encM_lt y))
    rw [RT.toM3_xor, toM3_encM, toM3_encM, toM3_encM]
    rfl
  have hfadd : f (x + y) = f x ^^^ f y := by
    unfold f
    rw [eadd, RT.actN_xor _ _ _ _ _ (encM_lt x) (encM_lt y)]
  refine hh.trans (Finset.card_le_card ?_)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have avoid (z : Square) (hz : (R22KBridge.destination c).testBit (f z) = true) : a i ≠ z := by
    intro h
    rw [h, hz] at hi
    cases hi
  exact ⟨avoid 0 h₀, avoid x hx, avoid y hy, avoid (x + y) (by rw [hfadd]; exact hxy)⟩

/-- The three archived rank-21 plane classes transported by invertible
left and right actions and optional transposition. -/
theorem archived_plane_count21 {x y : Square} {c : ℕ} (hc : c = 485 ∨ c = 487 ∨ c = 490)
    {t : Bool} {P Q : ℕ} (hP : C3.isGL P = true) (hQ : C3.isGL Q = true)
    (hx : (R22KBridge.destination c).testBit (C3.actN t P Q (encM x)) = true)
    (hy : (R22KBridge.destination c).testBit (C3.actN t P Q (encM y)) = true)
    (hxy : (R22KBridge.destination c).testBit
      (C3.actN t P Q (encM x) ^^^ C3.actN t P Q (encM y)) = true) : CubeCount x y 21 :=
  count_of_marked_plane (by omega) (marked_plane21 c hc) hP hQ hx hy hxy

/-- The other archived plane classes of lower bound twenty. -/
theorem archived_plane_count20 {x y : Square} {c : ℕ}
    (hc : c = 479 ∨ c = 484 ∨ c = 486 ∨ c = 488 ∨ c = 489 ∨ c = 491)
    {t : Bool} {P Q : ℕ} (hP : C3.isGL P = true) (hQ : C3.isGL Q = true)
    (hx : (R22KBridge.destination c).testBit (C3.actN t P Q (encM x)) = true)
    (hy : (R22KBridge.destination c).testBit (C3.actN t P Q (encM y)) = true)
    (hxy : (R22KBridge.destination c).testBit
      (C3.actN t P Q (encM x) ^^^ C3.actN t P Q (encM y)) = true) : CubeCount x y 20 := by
  apply count_of_marked_plane (by omega) _ hP hQ hx hy hxy
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact R22KBridge.classBounds (479, 20) (by decide +kernel) (by decide)
  · exact rr_fact_K3eD HC.rr_all 484 (by decide)
  · exact rr_fact_K3eD HC.rr_all 486 (by decide)
  · exact rr_fact_K3eD HC.rr_all 488 (by decide)
  · exact rr_fact_K3eD HC.rr_all 489 (by decide)
  · exact rr_fact_K3eD HC.rr_all 491 (by decide)

/-- A rank-21 cube plane cannot absorb five sites of a light contraction,
including up to three exterior sites. -/
theorem archived_light_plane_exclusion {A : Labels} {B C : Code} (ht : Identities A B C)
    {u : Vec} {v : Wide} (hu : u ≠ 0) (e : CubeChart v) (hw : wt (C (lineMap u v)) ≤ 5)
    {S : Slots} (hs : (S \ hits (C (lineMap u v))).card < 4) (hfive : 5 ≤ S.card)
    {x y : Square} {c : ℕ} (hc : c = 485 ∨ c = 487 ∨ c = 490)
    {t : Bool} {P Q : ℕ} (hP : C3.isGL P = true) (hQ : C3.isGL Q = true)
    (hx : (R22KBridge.destination c).testBit (C3.actN t P Q (encM x)) = true)
    (hy : (R22KBridge.destination c).testBit (C3.actN t P Q (encM y)) = true)
    (hxy : (R22KBridge.destination c).testBit
      (C3.actN t P Q (encM x) ^^^ C3.actN t P Q (encM y)) = true)
    (hkill : ∀ Y, squarePair x Y = 0 → squarePair y Y = 0 → e.input Y ∈ onSlots B Sᶜ) :
    False := by
  have h := light_pure_plane_occupancy ht archived_cube archived_point hu e hw hs
    (archived_plane_count21 hc hP hQ hx hy hxy) hkill
  omega

theorem lower28_of_rectangles (hr : RowBounds) (hp : PairBounds) {n : ℕ}
    (hn : HasAlgorithm n) : 28 ≤ n :=
  lower28_of_tables archived_cube archived_point archived_planes hr hp hn

end Lower28
