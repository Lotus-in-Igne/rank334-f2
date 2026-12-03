module
public import Lower28.ThinLift
public import Lower28.ThinSplit
public import Lower28.ThinPlane
public import Lower28.ThinRepeat

@[expose] public section

open scoped BigOperators
namespace Lower28

private theorem high_section {L b : Thin} (hp : pool L b) (hb : high b) :
    ∀ v : Bit2, bt L (thinMul b v) = v := by
  rcases hp with he | ⟨d, h, rfl, _⟩
  · exact he
  obtain ⟨z, hz, hzh⟩ := (show ∀ h : Bit2, ∃ z : Bit2, z ≠ 0 ∧ z ≠ h by decide +kernel) h
  obtain ⟨v, hv⟩ := hb z
  have he : dotProduct v d • h = z := by
    rw [← hv]
    funext j
    change (∑ i, v i * d i) * h j = ∑ i, v i * (d i * h j)
    simp only [Finset.sum_mul, mul_assoc]
  rcases (show ∀ x : K, x = 0 ∨ x = 1 by decide) (dotProduct v d) with e | e
  · exact (hz (by simpa [e] using he.symm)).elim
  · exact (hzh (by simpa [e] using he.symm)).elim

/-- On a proper agreement space there is room for only one section:
its two-dimensional image fills that space. -/
private theorem two_sections {L M b c : Thin} (hne : b ≠ c)
    (hbL : ∀ v, bt L (thinMul b v) = v) (hbM : ∀ v, bt M (thinMul b v) = v)
    (hcL : ∀ v, bt L (thinMul c v) = v) (hcM : ∀ v, bt M (thinMul c v) = v) :
    L = M := by
  let U := LinearMap.ker (bt L - bt M)
  have htop : U = ⊤ := by
    by_contra hn
    have hd := Submodule.finrank_lt hn
    rw [Module.finrank_pi, Fintype.card_fin] at hd
    let f : Bit2 →ₗ[K] Vec := (Matrix.of b).mulVecLin
    have hinj : Function.Injective f := Function.LeftInverse.injective hbL
    have hr : Module.finrank K (LinearMap.range f) = 2 := by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
    have hle : LinearMap.range f ≤ U := by
      rintro _ ⟨v, rfl⟩
      change bt L (thinMul b v) - bt M (thinMul b v) = 0
      rw [hbL, hbM, sub_self]
    have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hbc (v : Bit2) : thinMul b v = thinMul c v := by
      have hcv : thinMul c v ∈ U := by
        change bt L (thinMul c v) - bt M (thinMul c v) = 0
        rw [hcL, hcM, sub_self]
      rw [← heq] at hcv
      obtain ⟨w, hw⟩ := hcv
      change thinMul b w = thinMul c v at hw
      have hvw : w = v := by simpa only [hbL, hcL] using congrArg (bt L) hw
      exact hvw ▸ hw
    apply hne
    funext i
    exact dotProduct_eq _ _ fun v => congrFun (hbc v) i
  have he (v : Vec) : bt L v = bt M v := by
    have hv : v ∈ U := by rw [htop]; exact Submodule.mem_top
    exact sub_eq_zero.mp hv
  funext i j
  have hv := congrFun (he (Pi.single i 1)) j
  change dotProduct (Pi.single i 1) (fun r => L r j) =
    dotProduct (Pi.single i 1) (fun r => M r j) at hv
  simpa only [single_one_dotProduct] using hv

/-- A one-site change preserves two distinct sections. The replacement
therefore uses either the old label or the one missing from the pool. -/
private theorem replacement_label {B : ThinLabels} {J : Slots} {L b M c d : Thin}
    {k : Fin 27} (hk : k ∈ J) (h : PoolCover B J L b)
    (h' : PoolCover (Function.update B k d) J M c) : d = B k ∨ d = b := by
  obtain ⟨_, _, hpool, hall, hinj, hsize⟩ := h
  obtain ⟨_, _, hpool', _, hinj', _⟩ := h'
  let R := (heavy B J).erase k
  have hr : 1 < R.card := by
    have hcard : (heavy B J).card - 1 ≤ R.card := Finset.pred_card_le_card_erase
    split at hsize <;> omega
  have both (i : Fin 27) (hi : i ∈ R) : i ∈ J ∧
      (∀ v, bt L (thinMul (B i) v) = v) ∧ (∀ v, bt M (thinMul (B i) v) = v) := by
    obtain ⟨hik, hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨hiJ, hhigh⟩ := Finset.mem_filter.mp hi
    have hp := (hpool' i hiJ).2
    rw [Function.update_of_ne hik] at hp
    exact ⟨hiJ, high_section (hpool i hiJ).2 hhigh, high_section hp hhigh⟩
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hr
  obtain ⟨hiJ, hiL, hiM⟩ := both i hi
  obtain ⟨hjJ, hjL, hjM⟩ := both j hj
  have he := two_sections (fun e => hij (hinj i hiJ j hjJ e)) hiL hiM hjL hjM
  have hd : pool L d := by simpa only [he, Function.update_self] using (hpool' k hk).2
  by_cases hb : d = b
  · exact Or.inr hb
  obtain ⟨l, hl, heq⟩ := hall d hd hb
  have hlk : l = k := by
    by_contra hn
    apply hn
    apply hinj' l hl k hk
    simpa only [Function.update_self, Function.update_of_ne hn] using heq
  exact Or.inl (hlk ▸ heq.symm)

/-- Replace any pivot of a dyad sum and subtract its output coefficient
from the other sites in the sum. -/
private theorem thin_exchange {A : Labels} {B C : ThinLabels} {J Q : Slots}
    {a : Square} {b : Thin} {p : Fin 27} (hf : ThinFormula A B C J)
    (hQ : Q ⊆ J) (hs : DyadSum A B Q a b) (hp : p ∈ Q) :
    ∃ D, ThinFormula (Function.update A p a) (Function.update B p b) D J := by
  let D : ThinLabels := fun i => if i ∈ Q.erase p then C i - C p else C i
  refine ⟨D, ?_⟩
  intro j k l m r s
  have term (i : Fin 27) :
      Function.update A p a i j k * Function.update B p b i l r * D i m s =
        A i j k * B i l r * C i m s + (if i = p then a j k * b l r * C p m s else 0) -
          (if i ∈ Q then A i j k * B i l r * C p m s else 0) := by
    by_cases e : i = p
    · subst i
      simp [D, hp]
    · by_cases hi : i ∈ Q <;> simp [D, e, hi, mul_sub]
  simp_rw [term]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (hQ hp),
    Finset.sum_ite_mem, Finset.inter_eq_right.mpr hQ, ← Finset.sum_mul, ← hs j k l r,
    add_sub_cancel_right, hf j k l m r s]

private theorem single_dyad {A : Labels} {B : ThinLabels} {Q : Slots} {a : Square} {b : Thin}
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : DyadSum A B Q a b) (hq : Q.card ≤ 1) :
    ∃ i ∈ Q, a = A i ∧ b = B i := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hj
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hb
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hl
  have one : ∀ z : K, z ≠ 0 → z = 1 := by decide
  have he := hs j k l r
  rw [one _ hk, one _ hr, one_mul] at he
  have hpos : Q.Nonempty := by
    by_contra hn
    simp [Finset.not_nonempty_iff_eq_empty.mp hn] at he
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hq (Finset.card_pos.mpr hpos))
  rw [Finset.sum_singleton] at he
  have hn : A i j k * B i l r ≠ 0 := he ▸ one_ne_zero
  refine ⟨i, Finset.mem_singleton_self i, ?_, ?_⟩
  · funext x y
    simpa only [Finset.sum_singleton, one _ hr, one _ (right_ne_zero_of_mul hn), mul_one]
      using hs x y l r
  · funext x y
    simpa only [Finset.sum_singleton, one _ hk, one _ (left_ne_zero_of_mul hn), one_mul]
      using hs j k x y

private theorem no_high_repeat (hp : CubePoint) (h : ThinCovers)
    {A : Labels} {B C : ThinLabels} {J : Slots} (hf : ThinFormula A B C J) (hn : J.card = 15)
    {i j : Fin 27} (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j)
    (ha : A i = A j) (hh : high (B i + B j)) : False := by
  obtain ⟨L, b, hc⟩ := h A B C J hf hn
  have hsub : {i, j} ⊆ J := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have hsum : DyadSum A B {i, j} (A i) (B i + B j) := by
    intro x y l r
    simp only [Finset.sum_pair hne, Pi.add_apply, ha, mul_add]
  obtain ⟨D, hd⟩ := thin_exchange hf hsub hsum (Finset.mem_insert_self i {j})
  obtain ⟨M, c, hc'⟩ := h _ _ D J hd hn
  rcases replacement_label hi hc hc' with he | he
  · exact (thin_nonzero hp hf hn j hj).2.1 (add_eq_left.mp he)
  · exact no_thin_repeat hf hn hc (he ▸ hh) hi hj hne ha (thin_nonzero hp hf hn i hi).1 he

/-- Optimal two-column product spans are rigid once their right labels
are covered by sixteen-element pools. -/
theorem rigid_of_thin_cover (hp : CubePoint) (h : ThinCovers) : ThinRigid := by
  intro A B C J hf hn Q hQ a b ha hb hs
  by_cases hsmall : Q.card ≤ 1
  · obtain ⟨i, hi, hai, hbi⟩ := single_dyad ha hb hs hsmall
    exact ⟨i, hQ hi, hai, hbi⟩
  have htwo : 1 < Q.card := by omega
  obtain ⟨L, missing, hc⟩ := h A B C J hf hn
  have hmissing : b = missing := by
    by_contra hh
    have same (i : Fin 27) (hi : i ∈ Q) : b = B i := by
      obtain ⟨D, hd⟩ := thin_exchange hf hQ hs hi
      obtain ⟨M, c, hc'⟩ := h _ _ D J hd hn
      exact (replacement_label (hQ hi) hc hc').resolve_right hh
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp htwo
    exact hij (hc.2.2.2.2.1 i (hQ hi) j (hQ hj) ((same i hi).symm.trans (same j hj)))
  subst missing
  obtain ⟨hL, hpool, hlabels, _, hinj, hheavy⟩ := hc
  obtain ⟨p, hpn, hbp, hcut⟩ := thin_confined hf hn hheavy hQ hs
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show J.card < (Finset.univ : Slots).card by simp [hn])
  have hkQ : k ∉ Q := fun he => hk (hQ he)
  let A' := Function.update A k a
  let B' := Function.update B k b
  have oldA (i : Fin 27) (hi : i ∈ Q) : A' i = A i :=
    Function.update_of_ne (fun he : i = k => hkQ (he ▸ hi)) a A
  have oldB (i : Fin 27) (hi : i ∈ Q) : B' i = B i :=
    Function.update_of_ne (fun he : i = k => hkQ (he ▸ hi)) b B
  have newA : A' k = a := Function.update_self _ _ _
  have newB : B' k = b := Function.update_self _ _ _
  have hvalid : ∀ i ∈ insert k Q, A' i ≠ 0 ∧ pool L (B' i) ∧ bt (B' i) p = 0 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [newA, newB]
      exact ⟨ha, hpool, hbp⟩
    · rw [oldA i hi, oldB i hi]
      exact ⟨(thin_nonzero hp hf hn i (hQ hi)).1, (hlabels i (hQ hi)).2, hcut i hi⟩
  have hdistinct : ∀ i ∈ insert k Q, ∀ j ∈ insert k Q, B' i = B' j → i = j := by
    intro i hi j hj he
    rcases Finset.mem_insert.mp hi with rfl | hiQ <;> rcases Finset.mem_insert.mp hj with rfl | hjQ
    · rfl
    · rw [newB, oldB j hjQ] at he
      exact ((hlabels j (hQ hjQ)).1 he.symm).elim
    · rw [newB, oldB i hiQ] at he
      exact ((hlabels i (hQ hiQ)).1 he).elim
    · rw [oldB i hiQ, oldB j hjQ] at he
      exact hinj i (hQ hiQ) j (hQ hjQ) he
  have hz : DyadSum A' B' (insert k Q) 0 0 := by
    intro x y l r
    have he : (∑ i ∈ Q, A' i x y * B' i l r) = a x y * b l r := by
      rw [hs x y l r]
      exact Finset.sum_congr rfl fun i hi => by rw [oldA i hi, oldB i hi]
    rw [Finset.sum_insert hkQ, newA, newB, he]
    simpa using (show ∀ z : K, z + z = 0 by decide) (a x y * b l r) |>.symm
  obtain ⟨i, hi, j, hj, hij, he, hhigh⟩ :=
    thin_relation hpn hL (Finset.insert_nonempty k Q) hvalid hdistinct hz
  -- If the repeated pair uses the fresh site, exchange a different pivot.
  have fresh (i : Fin 27) (hi : i ∈ Q) (he : a = A i) (hh : high (b + B i)) : False := by
    obtain ⟨q, hq, hqi⟩ := Finset.exists_mem_ne htwo i
    obtain ⟨D, hd⟩ := thin_exchange hf hQ hs hq
    apply no_high_repeat hp h hd hn (hQ hq) (hQ hi) hqi
    · simpa only [Function.update_self, Function.update_of_ne hqi.symm] using he
    · simpa only [Function.update_self, Function.update_of_ne hqi.symm] using hh
  exfalso
  rcases Finset.mem_insert.mp hi with rfl | hiQ <;> rcases Finset.mem_insert.mp hj with rfl | hjQ
  · exact hij rfl
  · rw [newA, oldA j hjQ] at he
    rw [newB, oldB j hjQ] at hhigh
    exact fresh j hjQ he hhigh
  · rw [oldA i hiQ, newA] at he
    rw [oldB i hiQ, newB, add_comm] at hhigh
    exact fresh i hiQ he.symm hhigh
  · rw [oldA i hiQ, oldA j hjQ] at he
    rw [oldB i hiQ, oldB j hjQ] at hhigh
    exact no_high_repeat hp h hf hn (hQ hiQ) (hQ hjQ) hij he hhigh

end Lower28
