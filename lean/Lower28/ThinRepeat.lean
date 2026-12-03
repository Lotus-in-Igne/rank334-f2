module
public import Lower28.ThinSplit

@[expose] public section

open scoped BigOperators

namespace Lower28

private abbrev liftB (b : Thin) : Bit2 →ₗ[K] Vec := (Matrix.of b).mulVecLin
private abbrev act (a : Square) : Vec →ₗ[K] Vec := (Matrix.of a).mulVecLin

private theorem section_of_high {L b : Thin} (h : pool L b) (hb : high b) :
    ∀ x, bt L (liftB b x) = x := by
  rcases h with hs | ⟨d, f, rfl, _⟩
  · exact hs
  obtain ⟨y, hy, hyf⟩ := (show ∀ f : Bit2, ∃ y : Bit2, y ≠ 0 ∧ y ≠ f by decide +kernel) f
  obtain ⟨x, hx⟩ := hb y
  have he : y = dotProduct x d • f := by
    rw [← hx]
    funext k
    change (∑ i, x i * (d i * f k)) = (∑ i, x i * d i) * f k
    simp only [Finset.sum_mul, mul_assoc]
  rcases eq_zero_or_one_of_sq_eq_self (ZMod.pow_card (dotProduct x d)) with h0 | h1
  · exact (hy (by simpa [h0] using he)).elim
  · exact (hyf (by simpa [h1] using he)).elim

private theorem ker_dim {L : Thin} (hL : high L) : Module.finrank K (LinearMap.ker (bt L)) = 1 := by
  have hd := (bt L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hL, finrank_top] at hd
  simp only [Module.finrank_pi, Fintype.card_fin] at hd
  omega

private theorem ker_unique {L : Thin} (hL : high L) {x y : Vec}
    (hx : bt L x = 0) (hy : bt L y = 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) : x = y := by
  let x' : LinearMap.ker (bt L) := ⟨x, hx⟩
  let y' : LinearMap.ker (bt L) := ⟨y, hy⟩
  have hn : x' ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one (ker_dim hL) hn y'
  have he : a • x = y := congrArg Subtype.val ha
  rcases eq_zero_or_one_of_sq_eq_self (ZMod.pow_card a) with h0 | h1
  · exact (hy0 (by simpa [h0] using he.symm)).elim
  · simpa [h1] using he

-- Distinct nonzero two-bit vectors form a basis.
set_option synthInstance.maxSize 512 in
private theorem bits_span : ∀ x y z : Bit2, x ≠ 0 → y ≠ 0 → x ≠ y →
    z = 0 ∨ z = x ∨ z = y ∨ z = x + y := by decide +kernel

private theorem lift_ext {b c : Thin} (h : ∀ x, liftB b x = liftB c x) : b = c := by
  funext i
  exact dotProduct_eq _ _ fun x => congrFun (h x) i

private theorem lift_ext_two {b c : Thin} {x y : Bit2} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (he : liftB b x = liftB c x) (hf : liftB b y = liftB c y) : b = c := by
  apply lift_ext
  intro z
  rcases bits_span x y z hx hy hxy with h | h | h | h <;> simp only [h, map_zero, map_add, he, hf]

/-- Two sections agree somewhere outside zero since their difference
maps a two-dimensional space into the one-dimensional kernel. -/
private theorem sections_meet {L a b : Thin} (hL : high L)
    (ha : ∀ x, bt L (liftB a x) = x) (hb : ∀ x, bt L (liftB b x) = x) :
    ∃ x ≠ 0, liftB a x = liftB b x := by
  let f := LinearMap.codRestrict (LinearMap.ker (bt L)) (liftB a - liftB b) (by
    intro x
    change bt L (liftB a x - liftB b x) = 0
    rw [map_sub, ha, hb, sub_self])
  have hd : Module.finrank K (LinearMap.ker (bt L)) < Module.finrank K Bit2 := by
    rw [ker_dim hL, Module.finrank_fin_fun]
    decide
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hd)
  exact ⟨x, hx0, sub_eq_zero.mp (congrArg Subtype.val (show f x = 0 from hx))⟩

/-- Agreement at a nonzero width leaves only two possibilities for a
section. At the other basis vector its value lies in a two-element fibre. -/
private theorem no_triple {L a b c : Thin} (hL : high L)
    (ha : ∀ x, bt L (liftB a x) = x) (hb : ∀ x, bt L (liftB b x) = x)
    (hc : ∀ x, bt L (liftB c x) = x) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {x : Bit2} (hx : x ≠ 0) (he : liftB a x = liftB b x) (hf : liftB a x = liftB c x) : False := by
  obtain ⟨y, hy, hxy⟩ := (show ∀ x : Bit2, ∃ y : Bit2, y ≠ 0 ∧ x ≠ y by decide +kernel) x
  have hab' : liftB a y ≠ liftB b y := fun h => hab (lift_ext_two hx hy hxy he h)
  have hac' : liftB a y ≠ liftB c y := fun h => hac (lift_ext_two hx hy hxy hf h)
  have hh : liftB b y - liftB a y = liftB c y - liftB a y :=
    ker_unique hL (by rw [map_sub, hb, ha, sub_self]) (by rw [map_sub, hc, ha, sub_self])
      (sub_ne_zero.mpr hab'.symm) (sub_ne_zero.mpr hac'.symm)
  exact hbc (lift_ext_two hx hy hxy (he.symm.trans hf) (sub_left_inj.mp hh))

/-- The images of two distinct sections span all three spatial coordinates. -/
private theorem sections_span {L a b : Thin} (hL : high L) (hab : a ≠ b)
    (ha : ∀ x, bt L (liftB a x) = x) (hb : ∀ x, bt L (liftB b x) = x)
    (M : Vec →ₗ[K] Vec) (hma : ∀ x, M (liftB a x) = 0) (hmb : ∀ x, M (liftB b x) = 0) :
    ∀ z, M z = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, liftB a x ≠ liftB b x := by
    by_contra! hn
    exact hab (lift_ext hn)
  intro z
  let u := z - liftB a (bt L z)
  have hu : M u = 0 := by
    by_cases hz : u = 0
    · rw [hz, map_zero]
    have he : u = liftB a x - liftB b x :=
      ker_unique hL (by simp only [u, map_sub, ha, sub_self])
        (by rw [map_sub, ha, hb, sub_self]) hz (sub_ne_zero.mpr hx)
    rw [he, map_sub, hma, hmb, sub_self]
  simpa only [u, map_sub, hma, sub_zero] using hu

private theorem rotate_pair (a : Square) (b c : Thin) (x y : Bit2) :
    dotProduct (bt c (act a (liftB b x))) y =
      dotProduct x (bt b ((Matrix.of a).vecMul (thinMul c y))) := by
  change dotProduct ((Matrix.of c).vecMul ((Matrix.of a).mulVec ((Matrix.of b).mulVec x))) y =
    dotProduct x ((Matrix.of b).vecMul ((Matrix.of a).vecMul ((Matrix.of c).mulVec y)))
  rw [← Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
    Matrix.dotProduct_mulVec, dotProduct_comm]

private theorem bt_add (b c : Thin) (z : Vec) : bt (b + c) z = bt b z + bt c z := by
  funext j
  change (∑ k, z k * (b k j + c k j)) = (∑ k, z k * b k j) + ∑ k, z k * c k j
  simp only [mul_add, Finset.sum_add_distrib]

section

variable {A : Labels} {B C : ThinLabels} {J : Slots}
    (h : ThinFormula A B C J) (hn : J.card = 15) (hh : (heavy B J).card = 3)

include h hn hh

/-- A heavy label tests both widths, so its split duality transposes
to an identity (or a zero map) on the entire two-width space. -/
private theorem dual_high (k l : Fin 27) (hk : k ∈ heavy B J) (hl : l ∈ J) (x : Bit2) :
    bt (C l) (act (A k) (liftB (B l) x)) = if k = l then x else 0 := by
  obtain ⟨hkJ, hkB⟩ := Finset.mem_filter.mp hk
  apply dotProduct_eq
  intro y
  obtain ⟨z, rfl⟩ := hkB y
  rw [rotate_pair, thin_dual h hn hh k l hkJ hl z]
  by_cases he : k = l <;> simp [he]

private theorem low_of_repeat {i j : Fin 27} (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j)
    (hA : A i = A j) (hj0 : B j ≠ 0) : i ∉ heavy B J := by
  intro hheavy
  have hz (z : Vec) : bt (B j) z = 0 := by
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hheavy).2 (bt (B j) z)
    have he := thin_dual h hn hh i i hi hi y
    rw [if_pos rfl, hA, hy, thin_dual h hn hh j i hj hi z, if_neg hne.symm] at he
    exact he.symm
  apply hj0
  funext k r
  have he := congrFun (hz (Pi.single k 1)) r
  change dotProduct (Pi.single k 1) (fun m => B j m r) = 0 at he
  rwa [single_one_dotProduct] at he

/-- The two repeated sites together test both widths. At every other
site the repeated square label maps the B image into the C kernel. -/
private theorem dual_repeat {i j k : Fin 27} (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J)
    (hik : i ≠ k) (hjk : j ≠ k) (hA : A i = A j) (hs : high (B i + B j)) (x : Bit2) :
    bt (C k) (act (A i) (liftB (B k) x)) = 0 := by
  apply dotProduct_eq_zero
  intro y
  obtain ⟨z, rfl⟩ := hs y
  rw [bt_add, dotProduct_add, rotate_pair, thin_dual h hn hh i k hi hk z, if_neg hik,
    hA, rotate_pair, thin_dual h hn hh j k hj hk z, if_neg hjk]
  simp

end

/-- A repeated square label would kill the intersections of the three
surviving sections. Those intersections span the whole spatial space. -/
theorem no_thin_repeat {A : Labels} {B C : ThinLabels} {J : Slots} {L b : Thin}
    (h : ThinFormula A B C J) (hn : J.card = 15) (hc : PoolCover B J L b)
    (hhigh : high b) {i j : Fin 27} (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j)
    (hA : A i = A j) (h0 : A i ≠ 0) (hb : B i + B j = b) : False := by
  obtain ⟨hL, _, hpool, _, hinj, hh⟩ := hc
  rw [if_pos hhigh] at hh
  let H := heavy B J
  have hsub : H ⊆ J := Finset.filter_subset _ _
  have hi0 : B i ≠ 0 := fun he => (hpool j hj).1 (by simpa [he] using hb)
  have hj0 : B j ≠ 0 := fun he => (hpool i hi).1 (by simpa [he] using hb)
  have hiH : i ∉ H := low_of_repeat h hn hh hi hj hne hA hj0
  have hjH : j ∉ H := low_of_repeat h hn hh hj hi hne.symm hA.symm hi0
  have hsect (k : Fin 27) (hk : k ∈ H) : ∀ x, bt L (liftB (B k) x) = x :=
    section_of_high (hpool k (hsub hk)).2 (Finset.mem_filter.mp hk).2
  have hdist {k l : Fin 27} (hk : k ∈ H) (hl : l ∈ H) (hkl : k ≠ l) : B k ≠ B l :=
    fun he => hkl (hinj k (hsub hk) l (hsub hl) he)
  have hdiag (k : Fin 27) (hk : k ∈ H) (x : Bit2) :
      bt (C k) (act (A k) (liftB (B k) x)) = x := by
    rw [dual_high h hn hh k k hk (hsub hk), if_pos rfl]
  have hC (k : Fin 27) (hk : k ∈ H) : high (C k) :=
    fun x => ⟨act (A k) (liftB (B k) x), hdiag k hk x⟩
  let M := act (A i)
  have hkill (k : Fin 27) (hk : k ∈ H) (x : Bit2) : bt (C k) (M (liftB (B k) x)) = 0 :=
    dual_repeat h hn hh hi hj (hsub hk) (fun he => hiH (he.symm ▸ hk))
      (fun he => hjH (he.symm ▸ hk)) hA (hb ▸ hhigh) x
  -- On a common vector, the k-th square distinguishes the two C kernels.
  have hmeet {k l : Fin 27} (hk : k ∈ H) (hl : l ∈ H) (hkl : k ≠ l)
      {x : Bit2} (hx : x ≠ 0) (he : liftB (B k) x = liftB (B l) x) :
      M (liftB (B k) x) = 0 := by
    let y := act (A k) (liftB (B k) x)
    have hy : bt (C k) y = x := hdiag k hk x
    have hy0 : y ≠ 0 := fun hz => hx (by rw [← hy, hz, map_zero])
    have hyl : bt (C l) y = 0 := by
      unfold y
      rw [he, dual_high h hn hh k l hk (hsub hl), if_neg hkl]
    have hml : bt (C l) (M (liftB (B k) x)) = 0 := by rw [he, hkill l hl]
    by_contra hm
    have eq := ker_unique (hC l hl) hyl hml hy0 hm
    exact hx (by rw [← hy, eq, hkill k hk])
  -- Each section meets the other two at distinct nonzero widths.
  have hwhole {k l m : Fin 27} (hk : k ∈ H) (hl : l ∈ H) (hm : m ∈ H)
      (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) (z : Bit2) : M (liftB (B k) z) = 0 := by
    obtain ⟨x, hx, he⟩ := sections_meet hL (hsect k hk) (hsect l hl)
    obtain ⟨y, hy, hf⟩ := sections_meet hL (hsect k hk) (hsect m hm)
    have hxy : x ≠ y := by
      intro eq
      subst y
      exact no_triple hL (hsect k hk) (hsect l hl) (hsect m hm)
        (hdist hk hl hkl) (hdist hk hm hkm) (hdist hl hm hlm) hx he hf
    have hmx := hmeet hk hl hkl hx he
    have hmy := hmeet hk hm hkm hy hf
    rcases bits_span x y z hx hy hxy with hz | hz | hz | hz <;>
      simp only [hz, map_zero, map_add, hmx, hmy, add_zero]
  obtain ⟨k, hk, l, hl, m, hm, hkl, hkm, hlm⟩ :=
    Finset.two_lt_card.mp (show 2 < H.card by change 2 < (heavy B J).card; omega)
  have hM := sections_span hL (hdist hk hl hkl) (hsect k hk) (hsect l hl) M
    (hwhole hk hl hm hkl hkm hlm) (hwhole hl hk hm hkl.symm hlm hkm)
  apply h0
  funext r
  exact dotProduct_eq_zero _ fun z => congrFun (hM z) r

end Lower28
