module
public import Lower28.Thin

@[expose] public section

open scoped BigOperators

namespace Lower28

private abbrev Split (B : ThinLabels) (J : Slots) :=
  (i : J) → LinearMap.range (bt (B i))

private abbrev Block := Fin 3 → Fin 3 → Bit2

/-- The contribution of a slot is its A label tensored with a vector
in the image of its transposed B label. -/
private def assemble (A : Labels) (B : ThinLabels) (J : Slots) : Split B J →ₗ[K] Block where
  toFun y j k r := ∑ i : J, A i j k * (y i).val r
  map_add' y z := by ext j k r; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c y := by ext j k r; simp [mul_left_comm, Finset.mul_sum]

private def disassemble (B C : ThinLabels) (J : Slots) (x : Block) : Split B J :=
  fun i => (bt (B i)).rangeRestrict (fun l => ∑ m, ∑ s, x m l s * C i m s)

private theorem assemble_disassemble {A : Labels} {B C : ThinLabels} {J : Slots}
    (h : ThinFormula A B C J) (x : Block) :
    assemble A B J (disassemble B C J x) = x := by
  funext j k r
  let term (i : Fin 27) := A i j k * ∑ l, (∑ m, ∑ s, x m l s * C i m s) * B i l r
  change (∑ i : J, term i) = x j k r
  rw [Finset.sum_coe_sort J term]
  calc
    _ = ∑ l, ∑ m, ∑ s, x m l s * (∑ i ∈ J, A i j k * B i l r * C i m s) := by
      simp only [term, Finset.mul_sum, Finset.sum_comm (s := J), mul_comm, mul_left_comm]
    _ = x j k r := by
      unfold ThinFormula at h
      simp_rw [h]
      simp [ite_and, mul_ite]

private theorem bt_rank (b : Thin) :
    Module.finrank K (LinearMap.range (bt b)) ≤ 1 + if high b then 1 else 0 := by
  have hdim : Module.finrank K Bit2 = 2 := Module.finrank_fin_fun K
  by_cases hb : high b
  · rw [if_pos hb]
    exact (Submodule.finrank_le _).trans_eq hdim
  · rw [if_neg hb]
    have hn : LinearMap.range (bt b) ≠ ⊤ := fun he => hb (LinearMap.range_eq_top.mp he)
    have hlt := Submodule.finrank_lt hn
    omega

private theorem split_dim (B : ThinLabels) (J : Slots) :
    Module.finrank K (Split B J) ≤ J.card + (heavy B J).card := by
  rw [Module.finrank_pi_fintype]
  calc
    _ ≤ ∑ i : J, (1 + if high (B i) then 1 else 0) :=
      Finset.sum_le_sum fun i _ => bt_rank (B i)
    _ = ∑ i ∈ J, (1 + if high (B i) then 1 else 0) :=
      Finset.sum_coe_sort J (fun i => 1 + if high (B i) then 1 else 0)
    _ = _ := by simp [Finset.sum_add_distrib, heavy]

/-- The formula supplies a right inverse, so the split has rank eighteen. -/
private theorem split_nullity {A : Labels} {B C : ThinLabels} {J : Slots}
    (h : ThinFormula A B C J) :
    18 + Module.finrank K (LinearMap.ker (assemble A B J)) ≤ J.card + (heavy B J).card := by
  have hsurj : Function.Surjective (assemble A B J) :=
    fun x => ⟨disassemble B C J x, assemble_disassemble h x⟩
  have hdim : Module.finrank K Block = 18 := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_pi_fintype, Bit2]
  have he := (assemble A B J).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdim] at he
  exact he.le.trans (split_dim B J)

theorem thin_heavy {A : Labels} {B C : ThinLabels} {J : Slots}
    (h : ThinFormula A B C J) (hn : J.card = 15) : 3 ≤ (heavy B J).card := by
  have := split_nullity h
  omega

/-- Apply a common input to the B labels in Q, with zero in every other slot. -/
private def selectSlots (B : ThinLabels) (J Q : Slots) : Vec →ₗ[K] Split B J :=
  LinearMap.pi fun i : J => if i.val ∈ Q then (bt (B i)).rangeRestrict else 0

private theorem select_val (B : ThinLabels) (J Q : Slots) (p : Vec) (i : J) :
    (selectSlots B J Q p i).val = if i.val ∈ Q then bt (B i) p else 0 := by
  by_cases hi : i.val ∈ Q <;> simp [selectSlots, hi]

private theorem assemble_select {A : Labels} {B : ThinLabels} {J Q : Slots}
    {a : Square} {b : Thin} (hQ : Q ⊆ J) (hs : DyadSum A B Q a b) (p : Vec) :
    assemble A B J (selectSlots B J Q p) = fun j k r => a j k * bt b p r := by
  funext j k r
  let term (i : Fin 27) := A i j k * bt (B i) p r
  change (∑ i : J, A i j k * (selectSlots B J Q p i).val r) = _
  calc
    _ = ∑ i : J, if i.val ∈ Q then term i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [select_val]
      split_ifs <;> simp [term]
    _ = ∑ i ∈ Q, term i := by
      rw [Finset.sum_coe_sort J (fun i => if i ∈ Q then term i else 0),
        Finset.sum_ite_mem, Finset.inter_eq_right.mpr hQ]
    _ = ∑ l, p l * (∑ i ∈ Q, A i j k * B i l r) := by
      change (∑ i ∈ Q, A i j k * ∑ l, p l * B i l r) = _
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm]
    _ = _ := by
      change _ = a j k * ∑ l, p l * b l r
      simp only [← hs j k, Finset.mul_sum, mul_left_comm]

set_option maxHeartbeats 800000 in
/-- On the kernel of the new label, the selected contributions land in
the smaller kernel of the split. A nonzero common annihilator follows. -/
theorem thin_confined {A : Labels} {B C : ThinLabels} {J Q : Slots} {a : Square} {b : Thin}
    (h : ThinFormula A B C J) (hn : J.card = 15)
    (hh : if high b then (heavy B J).card = 3 else (heavy B J).card = 4)
    (hQ : Q ⊆ J) (hs : DyadSum A B Q a b) :
    ∃ p ≠ 0, bt b p = 0 ∧ ∀ i ∈ Q, bt (B i) p = 0 := by
  let U := LinearMap.ker (bt b)
  let V := LinearMap.ker (assemble A B J)
  have hlt : Module.finrank K V < Module.finrank K U := by
    have hV : 18 + Module.finrank K V ≤ J.card + (heavy B J).card := split_nullity h
    have hU : Module.finrank K (LinearMap.range (bt b)) + Module.finrank K U = 3 :=
      ((bt b).finrank_range_add_finrank_ker).trans (Module.finrank_fin_fun K)
    have hb := bt_rank b
    split_ifs at hh hb <;> omega
  let g := (selectSlots B J Q).domRestrict U
  have hg (p : U) : g p ∈ V := by
    change assemble A B J (selectSlots B J Q p.val) = 0
    rw [assemble_select hQ hs, show bt b p.val = 0 from p.property]
    ext j k r
    simp
  let f := g.codRestrict V hg
  have hk : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨p.val, fun e => hp0 (Subtype.ext e), p.property, ?_⟩
  intro i hi
  have he : selectSlots B J Q p.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hp)
  have hv := congrArg Subtype.val (congrFun he ⟨i, hQ hi⟩)
  simpa [select_val, hi] using hv

private theorem disassemble_outer (B C : ThinLabels) (J : Slots) (a : Square) (w : Bit2)
    (j : J) :
    (disassemble B C J (fun m l s => a m l * w s) j).val =
      bt (B j) ((Matrix.of a).vecMul (thinMul (C j) w)) := by
  apply congrArg (bt (B j))
  funext l
  change (∑ m, ∑ s, a m l * w s * C j m s) = ∑ m, (∑ s, C j m s * w s) * a m l
  simp only [Finset.mul_sum, mul_comm, mul_left_comm]

/-- With exactly three heavy labels, the right inverse is also a left
inverse. Read its value at j on a contribution from the single slot i. -/
theorem thin_dual {A : Labels} {B C : ThinLabels} {J : Slots}
    (h : ThinFormula A B C J) (hn : J.card = 15) (hh : (heavy B J).card = 3)
    (i j : Fin 27) (hi : i ∈ J) (hj : j ∈ J) (z : Vec) :
    bt (B j) ((Matrix.of (A i)).vecMul (thinMul (C j) (bt (B i) z))) =
      if i = j then bt (B i) z else 0 := by
  have hinj : Function.Injective (assemble A B J) := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have := split_nullity h
    omega
  let y := selectSlots B J {i} z
  have hy : assemble A B J y = fun m l s => A i m l * bt (B i) z s :=
    assemble_select (Finset.singleton_subset_iff.mpr hi) (by simp [DyadSum]) z
  have he : disassemble B C J (assemble A B J y) = y :=
    hinj (assemble_disassemble h _)
  rw [hy] at he
  have hv := congrArg Subtype.val (congrFun he ⟨j, hj⟩)
  rw [disassemble_outer, show y = selectSlots B J {i} z from rfl, select_val] at hv
  by_cases hij : i = j
  · subst j
    simpa using hv
  · simpa [hij, Ne.symm hij] using hv

end Lower28
