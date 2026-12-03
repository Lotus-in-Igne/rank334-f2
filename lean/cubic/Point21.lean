module
public import R22K.Final

public section

namespace R22KBridge

open RootSound

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The certificates used by the point root, assembled as in R22K.FinalAll. -/
theorem classBounds :
    ∀ p ∈ HC.T_K3eD_Cls.RL, p.1 ≠ 492 → HC.ClassLB p.1 p.2 :=
  R22K.Cap.hCap G2.Crown303.crown G2.Crown321.crown
    (fun r h => KC.h420.classLB r h NDX.h420.x420)
    (fun r h => KC.h450.classLB r h NDX.h450.x450)
    (fun r h => KC.h451.classLB r h NDX.h451.x451)
    (fun r h => KC.h454.classLB r h NDX.h454.x454)
    (fun r h => KC.h455.classLB r h NDX.h455.x455)
    (fun r h => KC.h456.classLB r h NDX.h456.x456)
    (fun r h => KC.h458.classLB r h NDX.h458.x458)
    (fun r h => KC.h460.classLB r h NDX.h460.x460)
    (fun r h => KC.h463.classLB r h NDX.h463.x463)
    (fun r h => KC.h464.classLB r h NDX.h464.x464)
    (fun r h => KC.h465.classLB r h NDX.h465.x465)
    (fun r h => KC.h469.classLB r h NDX.h469.x469)
    (fun r h => KC.h470.classLB r h NDX.h470.x470)
    (fun r h => KC.h471.classLB r h NDX.h471.x471)
    (fun r h => KC.h472.classLB r h NDX.h472.x472)
    (fun r h => KC.h473.classLB r h NDX.h473.x473)
    (fun r h => KC.h475.classLB r h NDX.h475.x475)
    (fun r h => KC.h476.classLB r h NDX.h476.x476)
    (fun r h => KC.h485.classLB r h NDX.h485.x485)
    (fun r h => KC.h487.classLB r h NDX.h487.x487)
    (fun r h => KC.h490.classLB r h NDX.h490.x490)

theorem class492 : HC.ClassLB 492 21 :=
  KJ.aggptc.point HC.rr_all classBounds

/-- The point bound in the archived development's nine-bit encoding. -/
theorem pointEncoded (v : ℕ) (hv : v < 512) : RT.Fact (Top.pmask v) 21 := by
  by_cases hz : v = 0
  · subst v
    rw [show Top.pmask 0 = 1 by decide +kernel]
    exact RT.fact_mono (by decide) (fun _ _ h => h) (Top.fact_zero HC.rr_all)
  · exact Top.point_fact HC.rr_all class492 v (Nat.pos_of_ne_zero hz) hv

/-- At least 21 first factors lie outside the binary span of any matrix label. -/
theorem point21 {n : ℕ} (a b c : Fin n → M3) (hd : IsDecomp a b c) (v : M3) :
    21 ≤ (Finset.univ.filter (fun s => a s ≠ 0 ∧ a s ≠ v)).card := by
  have hd' : IsDecomp (fun s => toM3 (HC.encM (a s))) b c := by
    simpa only [HC.toM3_encM] using hd
  have h := pointEncoded (HC.encM v) (HC.encM_lt v) n (fun s => HC.encM (a s)) b c
    (fun s => HC.encM_lt (a s)) hd'
  refine h.trans (Finset.card_le_card ?_)
  intro s hs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  have hout : ¬ (HC.encM (a s) = 0 ∨ HC.encM (a s) = HC.encM v) := by
    intro hin
    have he := (Top.pmask_bit (HC.encM v) (HC.encM (a s))).mpr hin
    rw [hs] at he
    cases he
  have hzero : HC.encM (0 : M3) = 0 := by decide +kernel
  exact ⟨fun e => hout (Or.inl (by rw [e, hzero])),
    fun e => hout (Or.inr (congrArg HC.encM e))⟩

end R22KBridge
