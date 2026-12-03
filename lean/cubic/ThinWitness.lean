module
public import Lower28.MaskData
public import HC.ClassLB

@[expose] public section

namespace R22KBridge

/-- Embed a row-major 3-by-2 label in the first two columns of a 3-by-3 label. -/
def expand (x : Nat) : Nat :=
  (x &&& 3) ||| ((x &&& 12) <<< 1) ||| ((x &&& 48) <<< 2)

/-- One cube action sends every marked thin label and each basis element of
the missing column into a representative whose published bound is at least `m`. -/
def HasWitness (d m : Nat) : Prop :=
  ∃ (t : Bool) (P Q c : Nat), C3.isGL P = true ∧ C3.isGL Q = true ∧
    c < 496 ∧ m ≤ HC.rrLB c ∧
    (∀ x : Fin 64, d.testBit x.val = true →
      (HC.KC c).testBit (C3.actN t P Q (expand x.val)) = true) ∧
    (∀ r : Fin 3, (HC.KC c).testBit (C3.actN t P Q (4 <<< (3 * r.val))) = true)

private structure Target where
  index : Nat
  bound : Nat
  mask : Nat

/-- Expand the class table once per target, outside the loop over thin labels. -/
private def target : Bool → Bool → Target
  | false, false => ⟨25, 12, 0xffff0000000000000000ffff0000000000000000000000000000000000000000ffff0000000000000000ffff⟩
  | false, true => ⟨88, 14, 0xffff0000000000000000ffff⟩
  | true, false => ⟨91, 14, 0xff0000000000ff0000000000000000ff000000000000000000ff⟩
  | true, true => ⟨92, 14, 0xff000000000000000000ff000000000000000000ff000000000000000000ff⟩

private theorem target_spec (a b : Bool) :
    let T := target a b
    T.index < 496 ∧ T.bound ≤ HC.rrLB T.index ∧ T.mask = HC.KC T.index := by
  cases a <;> cases b <;> decide +kernel

/-- Each block stores up to 64 witnesses, first entry in the low bits.
A 20-bit entry packs `P` and `Q` (9 bits each) and a 2-bit target index.
All actions transpose the input before multiplying. -/
private def pairData : Nat → Nat
  | 0 => 0x61c54e3254ea654f945466e54fb254e2254e9654eb454eb254f225451854f265466254fa654e1654f9654e2654e1454e3454f1454f34545425454a8cea854de854ec454dcc5466e8cfe854ca854fc454ecc54fa854ce85461c8cfe454eac54ee854da8545188cee454dac54fcc54cc454ccc54dc454fac54ce454cac54de4546628c5428c626cc622cc6268ca225461454a1454626546148c614cc622546228c
  | 1 => 0x66a8cf7854d1854e7454d5c548cc54e1e54d4e54f2e54e725454e54f4254d7854f18544cc8cf7454d3c54f5e54d3e54e6e548a854f5254e625453854f5854d38544a88cf545462acc66acc546cc542ccdca54daa54dfa54d9a54cc654cf654d7c54d1c545468c8c6544c454f7a54f1a54f4a54f2a54d7654d4654e7c54e1c548c454546544c48c4cccc4a8cc4c4cce9454ea25454a54f3254f1654fb454fa254
  | 2 => 0x54accd3a54d565454e8ccf854d9854df454cce54dae548ce54d1e54dc254d72544cc54fba5466ecce6a54cd654ef854f985465c8ccf454a5e54e9e54f4e54e2e54df25466a54d4254cba54d6a54518ccd6654dd854cb8545388cdd454dde54cbe54d6e548b854dd254d62544a854e3c54dee54a1e54cde54ebe54ee25462e54fd25462a8cd5854f3854e5454e5c54ece54cae54a5c54d9e54fc254ef25465c54
  | 3 => 0x666cc62ecc54ecc662ccfdc54cbc54fe654e5654efc54d9c546668ca565465454fca54caa54e7a54d1a54ec654f7654fbc54cdc54fd654e6654dfc54e9c54a5454666546548ccfa54f9a54d4a54e2a54ef654f4654654cc65ccc538cc61cccfea54e3a54ce65462e8cfd854eb854cd454eee54a1c54e5e54f3e54de25462a54d5254cea54
  | _ => 0

private def quadData : Nat → Nat
  | 0 => 0x2148c3268c214cc11a5c2a6cc3348c11a542948c3425c3525c322cc332cc2228c14254152542a28c3428c1429c3188c1588c322541189c1589c2a2d414a8c14a9c31454226d42a654294d43589c3189c222d43588c1188c3325434a9c34a8c316d432654334d4214543528c1529c31654326d422654314d431a8c31a9c214d4334542a6d42945411a9c11a8c3429c1428c22254332d4322d42a2543529c1528c
  | 1 => 0x1465426e9c0acd40e4d413c5c35ecc156d40aa9c0d4540aa8c2ee8c13e54176540ccd421c9c0c4d42a8d42e8d42e29c2e8cc2a8cc2e25c162cc172cc172d4162d40e8cc0a8cc2625c0e8d40a8d42629c3228c3185415854342541425c1185c1585c2a2cc3148c14a542a68c226cc14a5c294cc3585c3185c222cc352541525c31a542268c3168c31a5c314cc326cc3328c358541185434a5c334cc316cc34a54
  | 2 => 0x2ee5413e8c1768c0aa540d48c0cccc21c5c0c4cc2229c33854378542628c0e88c2a88c16254152d41385c3385c0a89c2a89c11c9c34ed4146d42ac5416e8c0e45422a8c156540dccc22e5c22a9c0d4d4142d43785c1785c2e89c0e89c2e88c0a88c1725433ed417c9c176d411e8c2cc540c45426a8c1665425c5c0aecc26a9c0e6d42a29c17854138542e28c32ecc15c5c166d40ea9c0e6540ea8c14e5429c8c
  | 3 => 0x2cc5c16ed417ccc17cd416ecc0dc540ae8c15c9c32ed40ea5c166cc14e8c29c541468c0ea540e68c26e5c0accc0e4cc358d4118d41728c2e8540a85435e5432e8c26ecc2eed42eecc26ed434e5c2cc9c14e5c0cc9c25c8c13c5417c5c33ecc176cc26a541668c2cc8c11e540c48c25c9c0aed426a5c0e6cc0ac5c13e9c2ac5c33e9c13c8c25c540ae540dc8c11ccc11ed411ecc11cd435ed413c9c0aa5c156cc
  | 4 => 0x0d45c1669c13acc37ad41665c0d49c37acc13ad4318d4158d41628c2a8540e854318cc358cc2225c3788c3388c26254152cc1389c3389c0a85c2a85c29cd421ccc21cd429ccc32e5435e8c22e8c15c542ac9c33e5c0ac9c13e5c34ecc11c5c146cc22a541568c16e542ac8c0e48c0dcd422e9c22a5c0d4cc142cc1789c3789c0e85c2e85c158cc118cc2a25c1788c1388c2e25415c8c22e5414e9c0cc5c34e9c
  | 5 => 0x21c8c3349c11ad42e45417c8c0ac5426e5433e8c3768c3748c37a540cc8c11c542c48c2548c13a5422acc26ad43545c3749c0e45c1769c2e45c3769c1465c0c49c3465c2c49c0eacc0aad42665c2549c3265c32a9c254d425ccc32e5c2945c16a9c374d40dc5c13ccc3269c376d416e9c13ed42949c2c4d42ccd429c9c32e9c25cd4254cc32a5c16e5c13ecc376cc13cd40dc9c374cc16a5c2cccc29c5c2c4cc
  | 6 => 0x3225c378cc138cc1625c31ad42269c3765433e5426e8c3149c14ad42c45411c8c0cc5434acc3345c3745437a8c2145c11acc2545413a8c3548c32a5434e8c21c543468c2668c16a5417c540ac8c2e48c22ad426acc3549c3745c1469c0c45c3469c2c45c0e49c1765c2e49c3765c0ead40aacc2669c2545c3229c1629c378d4138d431acc3145c32a8c354542265c14acc16a8c2665434ad42149c3465434e54
  | 7 => 0x3329c1729c338d4178d43325c178cc338cc1725c3169c346d411e9c14ed42a69c2e4d42acd42ee9c3165c266d437a9c22ecc35e5c2a65c354d413a9c0ae5c15ccc14ecc11e5c346cc22ed435e9c266cc37a5c2ee5c2accc2e4cc0ae9c15cd4354cc13a5c1569c0e65c32ad416acc0e69c1565c16ad432acc352d4342d4352cc342cc2e2d4262d4262cc2e2cc
  | _ => 0

private def allBelow (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec true (fun i ok => ok && f i) n

private theorem allBelow_sound {n : Nat} {f : Nat → Bool}
    (h : allBelow n f = true) (i : Nat) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (allBelow n f && f n) = true at h
    rw [Bool.and_eq_true] at h
    by_cases e : i = n
    · subst i
      exact h.2
    · exact ih h.1 (by omega)

private def valid (d m z : Nat) : Bool :=
  let P := z &&& 511
  let Q := (z >>> 9) &&& 511
  let T := target (z.testBit 19) (z.testBit 18)
  let inside := fun w => T.mask.testBit (C3.actN true P Q w)
  C3.isGL P && C3.isGL Q && decide (m ≤ T.bound) &&
    (allBelow 64 fun x => !d.testBit x || inside (expand x)) &&
    (allBelow 3 fun r => inside (4 <<< (3 * r)))

private theorem valid_sound {d m z : Nat} (h : valid d m z = true) : HasWitness d m := by
  let P := z &&& 511
  let Q := (z >>> 9) &&& 511
  let T := target (z.testBit 19) (z.testBit 18)
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hP, hQ, hm, hlabels, hcolumn⟩ := h
  obtain ⟨hc, hbound, hmask⟩ := target_spec (z.testBit 19) (z.testBit 18)
  refine ⟨true, P, Q, T.index, hP, hQ, hc, hm.trans hbound, ?_, ?_⟩
  · intro x hx
    have he := allBelow_sound hlabels x.val x.isLt
    simpa only [hx, Bool.not_true, Bool.false_or, hmask] using he
  · intro r
    have he := allBelow_sound hcolumn r.val r.isLt
    simpa only [hmask] using he

private def checkBlock {n : Nat} (d : Fin n → Nat) (m : Nat) (data : Nat → Nat)
    (b : Nat) : Bool :=
  allBelow 64 fun i =>
    if h : 64 * b + i < n then valid (d ⟨64 * b + i, h⟩) m (data b >>> (20 * i))
    else true

private theorem readBlock {n m : Nat} {d : Fin n → Nat} {data : Nat → Nat}
    (h : allBelow ((n + 63) / 64) (checkBlock d m data) = true) (k : Fin n) :
    HasWitness (d k) m := by
  let b := k.val / 64
  let i := k.val % 64
  have he : 64 * b + i = k.val := by omega
  have hblock := allBelow_sound h b (by omega)
  have hentry := allBelow_sound hblock i (by omega)
  simp only [he, dif_pos k.isLt] at hentry
  exact valid_sound hentry

private theorem checkedPairs : allBelow 4 (checkBlock Lower28.pairMask 14 pairData) = true := by
  decide +kernel

private theorem checkedQuads : allBelow 8 (checkBlock Lower28.quadMask 12 quadData) = true := by
  decide +kernel

theorem pair_witness (k : Fin 245) : HasWitness (Lower28.pairMask k) 14 :=
  readBlock checkedPairs k

theorem quad_witness (k : Fin 504) : HasWitness (Lower28.quadMask k) 12 :=
  readBlock checkedQuads k

/-- Read the thin label carried by the first two columns of a cube label. -/
def firstTwo (w : Nat) : Nat :=
  (w &&& 3) ||| ((w >>> 1) &&& 12) ||| ((w >>> 2) &&& 48)

/-- The inverse image under deletion of the third column, including the
zero thin label. In particular this mask contains every third-column label. -/
def liftedMask (d : Nat) : Nat := below 512
where
  below (n : Nat) : Nat :=
    Nat.rec 0 (fun w mask =>
      if firstTwo w = 0 ∨ d.testBit (firstTwo w) = true then mask ||| (2 ^ w) else mask) n

private theorem liftBelow_bit (d n w : Nat) :
    (liftedMask.below d n).testBit w = true ↔
      w < n ∧ (firstTwo w = 0 ∨ d.testBit (firstTwo w) = true) := by
  induction n with
  | zero =>
    change (0 : Nat).testBit w = true ↔ _
    simp
  | succ n ih =>
    change (if firstTwo n = 0 ∨ d.testBit (firstTwo n) = true then
      liftedMask.below d n ||| (2 ^ n) else liftedMask.below d n).testBit w = true ↔ _
    by_cases e : w = n
    · subst w
      simp only [Nat.lt_irrefl, false_and] at ih
      split <;> simp_all
    · have he : w < n + 1 ↔ w < n := by omega
      split
      · simp only [Nat.testBit_or, Nat.testBit_two_pow_of_ne (Ne.symm e), Bool.or_false, ih, he]
      · rw [ih, he]

theorem liftedMask_bit (d w : Nat) (hw : w < 512) :
    (liftedMask d).testBit w = true ↔ firstTwo w = 0 ∨ d.testBit (firstTwo w) = true := by
  rw [liftedMask, liftBelow_bit, and_iff_right hw]

private def extra (w r : Nat) : Nat :=
  if w.testBit (3 * r + 2) then 4 <<< (3 * r) else 0

private def splitOK (w : Nat) : Bool :=
  decide (firstTwo w < 64 ∧ expand (firstTwo w) < 512 ∧
    w = expand (firstTwo w) ^^^ extra w 0 ^^^ extra w 1 ^^^ extra w 2)

private theorem splitChecked : allBelow 512 splitOK = true := by decide +kernel

/-- Apply the published class bounds to all third-column completions at once.
Supply `HC.rr_all` for `hrr` in a module importing `HC.RRTable`. -/
theorem HasWitness.fact {d m : Nat} (h : HasWitness d m) (hrr : HC.RRAll) :
    RT.Fact (liftedMask d) m := by
  obtain ⟨t, P, Q, c, hP, hQ, hc, hm, hthin, hcol⟩ := h
  have hf : RT.Fact (HC.KC c) m :=
    RT.fact_mono hm (fun _ _ hi => hi) (HC.rr_fact_K3eD hrr c hc)
  apply HC.fact_transport (t := t) hP hQ _ hf
  intro w hw hin
  let good (u : Nat) := u < 512 ∧ RT.inK RT.K3eD_Cls.CL c (C3.actN t P Q u) = true
  have hzero : good 0 := by
    refine ⟨by decide, ?_⟩
    rw [RT.actN_zero, RT.inK_zero]
  have hxor {a b : Nat} (ha : good a) (hb : good b) : good (a ^^^ b) := by
    refine ⟨RootSound.TransBits.xor_lt _ _ ha.1 hb.1, ?_⟩
    rw [RT.actN_xor _ _ _ _ _ ha.1 hb.1]
    exact RT.inK_xor (C3.actN_lt _ _ _ _) (C3.actN_lt _ _ _ _) ha.2 hb.2
  have hbit (u : Nat) :
      (HC.KC c).testBit (C3.actN t P Q u) = RT.inK RT.K3eD_Cls.CL c (C3.actN t P Q u) :=
    RT.kM_testBit _ _ _ (C3.actN_lt _ _ _ _)
  have hsplit := allBelow_sound splitChecked w hw
  unfold splitOK at hsplit
  obtain ⟨hsmall, hexp, he⟩ := of_decide_eq_true hsplit
  have hu : good (expand (firstTwo w)) := by
    rcases (liftedMask_bit d w hw).mp hin with hz | hd
    · rw [hz]
      exact hzero
    · exact ⟨hexp, (hbit _).symm.trans (hthin ⟨firstTwo w, hsmall⟩ hd)⟩
  have hr (r : Fin 3) : good (extra w r.val) := by
    unfold extra
    split
    · have hlt : ∀ i : Fin 3, (4 <<< (3 * i.val)) < 512 := by decide +kernel
      exact ⟨hlt r, (hbit _).symm.trans (hcol r)⟩
    · exact hzero
  rw [hbit, he]
  exact (hxor (hxor (hxor hu (hr 0)) (hr 1)) (hr 2)).2

end R22KBridge
