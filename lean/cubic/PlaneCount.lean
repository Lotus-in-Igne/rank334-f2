module
public import HighAnchor
public import PlaneWitness


public section
open RootSound RT HC
namespace R22KBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem dest_ok (c : Nat) (h : 479 ≤ c) (g : c ≤ 491) :
    destination c = HC.KC c ∧ 19 ≤ rrLB c := by
  interval_cases c <;> decide +kernel

private theorem class_fact (rr : HC.RRAll) (c : Nat) (h : 479 ≤ c) (g : c ≤ 491) :
    RT.Fact (destination c) 19 := by
  obtain ⟨he, hb⟩ := dest_ok c h g
  rw [he]
  exact RT.fact_mono hb (fun _ _ hx => hx) (rr_fact_K3eD rr c (by omega))

private theorem enc_sum (x y : M3) : HC.encM (x + y) = HC.encM x ^^^ HC.encM y := by
  apply C3.toM3_inj (HC.encM_lt _)
    (RootSound.TransBits.xor_lt _ _ (HC.encM_lt x) (HC.encM_lt y))
  rw [RT.toM3_xor, HC.toM3_encM, HC.toM3_encM, HC.toM3_encM]

/-- All two-dimensional spaces containing a matrix of rank at least two
lie in classes 479 through 491. Both witness actions preserve decompositions. -/
theorem plane19 (rr : HC.RRAll) {n : ℕ} (a b c : Fin n → M3) (hd : IsDecomp a b c) (x y : M3)
    (hn : ¬ ∃ u v : Fin 3 → ZMod 2, x = fun i j => u i * v j) :
    19 ≤ (Finset.univ.filter fun i => a i ≠ 0 ∧ a i ≠ x ∧ a i ≠ y ∧ a i ≠ x + y).card := by
  obtain ⟨t, P, Q, hP, hQ, he⟩ := highAnchor (encM x) (encM_lt x) (by rwa [toM3_encM])
  let f := C3.actN t P Q
  obtain ⟨r, D, E, k, hD, hE, kl, ku, hx, hy, hz⟩ :=
    planeWitness (f (encM x)) (f (encM y)) he (C3.actN_lt _ _ _ _)
  let F (s : M3) := C3.actN r D E (f (encM s))
  have hs : IsDecomp (fun i => toM3 (encM (a i))) b c := by
    simpa only [toM3_encM] using hd
  obtain ⟨b₁, c₁, h₁⟩ := C3.isDecomp_actN (t := t) hs hP hQ
  obtain ⟨b₂, c₂, h₂⟩ := C3.isDecomp_actN (t := r) h₁ hD hE
  have bound := class_fact rr k kl ku n (fun i => F (a i)) b₂ c₂
    (fun _ => C3.actN_lt _ _ _ _) h₂
  have he0 : encM (0 : M3) = 0 := by decide +kernel
  have h0 : (destination k).testBit (F 0) = true := by
    simp only [F, f, he0, RT.actN_zero]
    rw [(dest_ok k kl ku).1]
    exact Top.kM_zero_bit _ _
  have hplus : F (x + y) = F x ^^^ F y := by
    unfold F f
    rw [enc_sum, RT.actN_xor _ _ _ _ _ (encM_lt _) (encM_lt _),
      RT.actN_xor _ _ _ _ _ (C3.actN_lt _ _ _ _) (C3.actN_lt _ _ _ _)]
  refine bound.trans (Finset.card_le_card ?_)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have neq (s : M3) (hh : (destination k).testBit (F s) = true) : a i ≠ s := by
    intro hh'
    rw [hh', hh] at hi
    cases hi
  exact ⟨neq 0 h0, neq x hx, neq y hy, neq (x + y) (by rw [hplus]; exact hz)⟩

end R22KBridge
