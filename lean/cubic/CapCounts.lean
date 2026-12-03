module
public import Lower28.ThinCount
public import ThinWitness


public section
open RootSound RT HC
namespace Lower28

private theorem enc_third : ∀ i : Fin 3, HC.encM (third i) = 4 <<< (3 * i.val) := by
  decide +kernel

private theorem enc_thin : ∀ x : Six, HC.encM (embedThin x) = R22KBridge.expand x.val := by
  decide +kernel

private theorem count_of_witness (rr : HC.RRAll) {d k : ℕ} (h : R22KBridge.HasWitness d k) :
    countAway d k := by
  classical
  obtain ⟨t, P, Q, w, hP, hQ, hw, hr, ha, hb⟩ := h
  intro n a b c eq
  have eq' : IsDecomp (fun i => toM3 (encM (a i))) b c := by
    rw [show (fun i => toM3 (encM (a i))) = a from funext (fun i => toM3_encM (a i))]
    exact eq
  obtain ⟨b', c', eq''⟩ := C3.isDecomp_actN (t := t) eq' hP hQ
  have hg : RT.Fact (HC.KC w) (HC.rrLB w) := rr_fact_K3eD rr w hw
  have hs := hg n (fun i => C3.actN t P Q (encM (a i))) b' c'
    (fun i => C3.actN_lt _ _ _ _) eq''
  refine le_trans (hr.trans hs) (Finset.card_le_card ?_)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro he
  simp only [extras, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at he
  rcases he with ⟨r, hr'⟩ | ⟨x, hx, heq⟩
  · rw [← hr', enc_third, hb r] at hi
    cases hi
  · rw [← heq, enc_thin, ha x hx] at hi
    cases hi

theorem caps_of_rr (rr : HC.RRAll) : ThinCaps :=
  caps_of_counts (fun i => count_of_witness rr (R22KBridge.pair_witness i))
    (fun i => count_of_witness rr (R22KBridge.quad_witness i))

end Lower28
