module
public import Lower28.Thin

@[expose] public section

open scoped BigOperators

namespace Lower28

private def IsSection (L b : Thin) : Prop := ∀ z, bt L (thinMul b z) = z

private def outer (d : Vec) (h : Bit2) : Thin := fun i j => d i * h j

private lemma outer_apply (d : Vec) (h z : Bit2) :
    thinMul (outer d h) z = dotProduct h z • d := by
  funext i
  change (∑ j, d i * h j * z j) = (∑ j, h j * z j) * d i
  rw [mul_comm, Finset.mul_sum]
  simp only [mul_assoc]

private lemma transpose_pair (b : Thin) (p : Vec) (z : Bit2) :
    dotProduct p (thinMul b z) = dotProduct (bt b p) z :=
  Matrix.dotProduct_mulVec p (Matrix.of b) z

private lemma section_high {L b : Thin} (hb : IsSection L b) : high b := by
  intro z
  refine ⟨thinMul L z, dotProduct_eq _ _ ?_⟩
  intro w
  rw [← transpose_pair, dotProduct_comm, transpose_pair, hb w, dotProduct_comm]

private def normalSpace (p : Vec) : Submodule K Vec := LinearMap.ker (dotProductBilin K K p)

private lemma normal_mul {b : Thin} {p : Vec} (hb : bt b p = 0) (z : Bit2) :
    thinMul b z ∈ normalSpace p := by
  change dotProduct p (thinMul b z) = 0
  rw [transpose_pair, hb, zero_dotProduct]

private lemma normal_outer {L : Thin} {p d : Vec} {h : Bit2}
    (he : dotProduct h (bt L d) = 1) (hb : bt (outer d h) p = 0) : d ∈ normalSpace p := by
  simpa only [outer_apply, he, one_smul] using normal_mul hb (bt L d)

private lemma section_inj {p : Vec} (hp : p ≠ 0) {L b : Thin}
    (hs : IsSection L b) (hb : bt b p = 0) :
    Function.Injective ((bt L).domRestrict (normalSpace p)) := by
  have hf : (dotProductBilin K K p : Module.Dual K Vec) ≠ 0 := by
    intro he
    exact hp (dotProduct_eq_zero p (fun z => DFunLike.congr_fun he z))
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  change Module.finrank K (normalSpace p) + 1 = Module.finrank K Vec at hd
  have hdim : Module.finrank K (normalSpace p) = Module.finrank K Bit2 := by
    rw [show Module.finrank K Vec = 3 by simp [Vec]] at hd
    rw [show Module.finrank K Bit2 = 2 by simp [Bit2]]
    omega
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr
  exact fun z => ⟨⟨thinMul b z, normal_mul hb z⟩, hs z⟩

private lemma section_unique {p : Vec} (hp : p ≠ 0) {L b c : Thin}
    (hs : IsSection L b) (ht : IsSection L c) (hb : bt b p = 0) (hc : bt c p = 0) : b = c := by
  have he (z : Bit2) : thinMul b z = thinMul c z := by
    have h : (⟨thinMul b z, normal_mul hb z⟩ : normalSpace p) =
        ⟨thinMul c z, normal_mul hc z⟩ := section_inj hp hs hb ((hs z).trans (ht z).symm)
    exact congrArg Subtype.val h
  funext i j
  simpa [thinMul, Matrix.mulVec_single_one] using congrFun (he (Pi.single j 1)) i

private def test (f : Module.Dual K Vec) (v : Bit2) : Module.Dual K Thin where
  toFun b := f (thinMul b v)
  map_add' b c := by
    change f ((Matrix.of b + Matrix.of c).mulVec v) = _
    rw [Matrix.add_mulVec, map_add]
    rfl
  map_smul' a b := by
    change f ((a • Matrix.of b).mulVec v) = _
    rw [Matrix.smul_mulVec, map_smul]
    rfl

private lemma one_of_bit {a : K} (ha : a ≠ 0) : a = 1 :=
  (eq_zero_or_one_of_sq_eq_self (ZMod.pow_card a)).resolve_left ha

set_option synthInstance.maxSize 512 in
/-- A matrix coefficient vanishing on the identity isolates a complementary
pair among the six rank-one idempotents of the binary two-space. -/
private lemma detect_pair : ∀ u h : Bit2, dotProduct h u = 1 → ∃ v t : Bit2,
    dotProduct t v = 0 ∧ dotProduct h v = 1 ∧ dotProduct t u = 1 ∧
    ∀ u' h' : Bit2, dotProduct h' u' = 1 → dotProduct h' v = 1 → dotProduct t u' = 1 →
      (u' = u ∧ h' = h) ∨
      (u' ≠ u ∧ ∀ w, dotProduct h w • u + dotProduct h' w • u' = w) := by
  decide +kernel

set_option synthInstance.maxSize 512 in
private lemma normal_span : ∀ p d k : Vec, p ≠ 0 → dotProduct p d = 0 → dotProduct p k = 0 →
    d ≠ 0 → k ≠ 0 → d ≠ k → ∀ x : Vec, dotProduct p x = 0 →
    x = 0 ∨ x = d ∨ x = k ∨ x = d + k := by
  decide +kernel

private lemma separate_vec : ∀ d k : Vec, d ≠ 0 → k ≠ 0 → d ≠ k →
    ∃ a : Vec, dotProduct a d = 1 ∧ dotProduct a (d + k) = 0 := by
  decide +kernel

/-- On a transverse plane the test sees a complementary pair. On a plane
meeting the kernel it distinguishes the two possible lifts of a single image. -/
private lemma separate_outer {L : Thin} {p d : Vec} {h : Bit2} (hp : p ≠ 0)
    (he : dotProduct h (bt L d) = 1) (hb : bt (outer d h) p = 0) :
    ∃ F : Module.Dual K Thin, F (outer d h) = 1 ∧
      ∀ c, pool L c → bt c p = 0 → F c ≠ 0 → c = outer d h ∨ IsSection L (outer d h + c) := by
  obtain ⟨v, t, htv, hhv, htu, hpair⟩ := detect_pair (bt L d) h he
  have hd := normal_outer he hb
  by_cases hin : Function.Injective ((bt L).domRestrict (normalSpace p))
  · let F := test ((dotProductBilin K K t).comp (bt L)) v
    have hF (e : Vec) (g : Bit2) :
        F (outer e g) = dotProduct g v * dotProduct t (bt L e) := by
      change dotProduct t (bt L (thinMul (outer e g) v)) = _
      rw [outer_apply, map_smul, dotProduct_smul, smul_eq_mul]
    refine ⟨F, by rw [hF, hhv, htu, one_mul], ?_⟩
    intro c hc hcp hn
    rcases hc with hs | ⟨e, g, hc, heg⟩
    · change dotProduct t (bt L (thinMul c v)) ≠ 0 at hn
      exact (hn (by rw [hs v, htv])).elim
    change c = outer e g at hc
    subst c
    rw [hF, mul_ne_zero_iff] at hn
    rcases hpair (bt L e) g heg (one_of_bit hn.1) (one_of_bit hn.2) with ⟨heq, hg⟩ | ⟨_, hsum⟩
    · have ee : (⟨e, normal_outer heg hcp⟩ : normalSpace p) = ⟨d, hd⟩ := hin heq
      exact Or.inl (congrArg₂ outer (congrArg Subtype.val ee) hg)
    · right
      intro w
      have hadd : thinMul (outer d h + outer e g) w =
          thinMul (outer d h) w + thinMul (outer e g) w := Matrix.add_mulVec _ _ _
      rw [hadd, outer_apply, outer_apply, map_add, map_smul, map_smul, hsum]
  · have hk : LinearMap.ker ((bt L).domRestrict (normalSpace p)) ≠ ⊥ :=
      fun h => hin (LinearMap.ker_eq_bot.mp h)
    obtain ⟨k, hkL, hkn⟩ := (Submodule.ne_bot_iff _).mp hk
    change bt L k.val = 0 at hkL
    have hk0 : k.val ≠ 0 := fun e => hkn (Subtype.ext e)
    have hd0 : d ≠ 0 := by rintro rfl; simp at he
    have hdk : d ≠ k.val := by intro e; simp [e, hkL] at he
    obtain ⟨a, had, hak⟩ := separate_vec d k.val hd0 hk0 hdk
    let F := test (dotProductBilin K K a) v
    have hF (e : Vec) (g : Bit2) :
        F (outer e g) = dotProduct g v * dotProduct a e := by
      change dotProduct a (thinMul (outer e g) v) = _
      rw [outer_apply, dotProduct_smul, smul_eq_mul]
    refine ⟨F, by rw [hF, hhv, had, one_mul], ?_⟩
    intro c hc hcp hn
    rcases hc with hs | ⟨e, g, hc, heg⟩
    · exact (hin (section_inj hp hs hcp)).elim
    change c = outer e g at hc
    subst c
    rw [hF, mul_ne_zero_iff] at hn
    have ee : e = d := by
      rcases normal_span p d k.val hp hd k.property hd0 hk0 hdk e (normal_outer heg hcp) with
        ez | ed | ek | es
      · simp [ez] at heg
      · exact ed
      · simp [ek, hkL] at heg
      · exact (hn.2 (es ▸ hak)).elim
    subst e
    rcases hpair (bt L d) g heg (one_of_bit hn.1) htu with ⟨_, hg⟩ | ⟨hne, _⟩
    · exact Or.inl (congrArg (outer d) hg)
    · exact (hne rfl).elim

private lemma apply_relation {A : Labels} {B : ThinLabels} {Q : Slots}
    (hz : DyadSum A B Q 0 0) (F : Module.Dual K Thin) :
    ∑ i ∈ Q, F (B i) • A i = 0 := by
  funext j k
  have h : (∑ i ∈ Q, A i j k • B i) = 0 := by
    funext l r
    simpa [Finset.sum_apply] using (hz j k l r).symm
  simpa [Finset.sum_apply, map_sum, mul_comm] using congrArg F h

/-- Any nonempty dependence among distinct pooled labels on one plane
contains a complementary pair with equal square coefficients. -/
theorem thin_relation {A : Labels} {B : ThinLabels} {Q : Slots} {L : Thin} {p : Vec}
    (hp : p ≠ 0) (hL : high L) (hn : Q.Nonempty)
    (hi : ∀ i ∈ Q, A i ≠ 0 ∧ pool L (B i) ∧ bt (B i) p = 0)
    (hinj : ∀ i ∈ Q, ∀ j ∈ Q, B i = B j → i = j)
    (hz : DyadSum A B Q 0 0) :
    ∃ i ∈ Q, ∃ j ∈ Q, i ≠ j ∧ A i = A j ∧ high (B i + B j) := by
  classical
  have pick : ∃ i ∈ Q, ∃ F : Module.Dual K Thin, F (B i) = 1 ∧
      ∀ j ∈ Q, F (B j) ≠ 0 → j = i ∨ IsSection L (B i + B j) := by
    by_cases hall : ∀ i ∈ Q, IsSection L (B i)
    · obtain ⟨i, him⟩ := hn
      obtain ⟨u, hu⟩ := hL (Pi.single 0 1)
      let F := test ((LinearMap.proj 0).comp (bt L)) (bt L u)
      refine ⟨i, him, F, ?_, fun j hj _ => Or.inl (hinj j hj i him ?_)⟩
      · change bt L (thinMul (B i) (bt L u)) 0 = 1
        rw [hall i him _, hu, Pi.single_eq_same]
      · exact section_unique hp (hall j hj) (hall i him) (hi j hj).2.2 (hi i him).2.2
    push Not at hall
    obtain ⟨i, him, hns⟩ := hall
    obtain ⟨d, h, he, hd⟩ := ((hi i him).2.1).resolve_left hns
    change B i = outer d h at he
    obtain ⟨F, hF, hsep⟩ := separate_outer hp hd (he ▸ (hi i him).2.2)
    rw [← he] at hF hsep
    refine ⟨i, him, F, hF, ?_⟩
    intro j hj hn
    exact (hsep _ (hi j hj).2.1 (hi j hj).2.2 hn).imp_left (hinj j hj i him)
  obtain ⟨i, him, F, hF, hsep⟩ := pick
  have hs := apply_relation hz F
  have hex : ∃ j ∈ Q, j ≠ i ∧ F (B j) ≠ 0 := by
    by_contra! he
    rw [Finset.sum_eq_single_of_mem i him (by
      intro j hj hji
      simp [he j hj hji]), hF, one_smul] at hs
    exact (hi i him).1 hs
  obtain ⟨j, hj, hji, hFj⟩ := hex
  have hsj := (hsep j hj hFj).resolve_left hji
  have hnormal (k : Fin 27) (hk : k ∈ Q) : bt (B i + B k) p = 0 := by
    change (Matrix.of (B i) + Matrix.of (B k)).vecMul p = 0
    rw [Matrix.vecMul_add]
    change bt (B i) p + bt (B k) p = 0
    rw [(hi i him).2.2, (hi k hk).2.2, add_zero]
  have hrest (k : Fin 27) (hk : k ∈ Q) (hki : k ≠ i) (hkj : k ≠ j) : F (B k) = 0 := by
    by_contra hn
    have hsk := (hsep k hk hn).resolve_left hki
    have he := section_unique hp hsk hsj (hnormal k hk) (hnormal j hj)
    exact hkj (hinj k hk j hj (add_left_cancel he))
  have hsub : {i, j} ⊆ Q := Finset.insert_subset him (Finset.singleton_subset_iff.mpr hj)
  rw [← Finset.sum_subset hsub (by
    intro k hk hout
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hout
    simp [hrest k hk hout.1 hout.2])] at hs
  simp only [Finset.sum_pair hji.symm, hF, one_of_bit hFj, one_smul] at hs
  have he : A i = A j := by
    funext r s
    exact CharTwo.add_eq_zero.mp (congrFun (congrFun hs r) s)
  exact ⟨i, him, j, hj, hji.symm, he, section_high hsj⟩

end Lower28
