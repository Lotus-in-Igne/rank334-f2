module
public import Lower28.Geo

@[expose] public section

open scoped BigOperators

namespace Lower28

def CubeEq {n : ℕ} (a b c : Fin n → Square) : Prop :=
  ∀ (i j j' k k' i' : Fin 3),
    ∑ s, a s i j * b s j' k * c s k' i' = if j = j' ∧ k = k' ∧ i = i' then 1 else 0

def CubeCount (x y : Square) (m : ℕ) : Prop :=
  ∀ (n : ℕ) (a b c : Fin n → Square), CubeEq a b c →
    m ≤ (Finset.univ.filter fun i => a i ≠ 0 ∧ a i ≠ x ∧ a i ≠ y ∧ a i ≠ x + y).card

def Aligned (x y : Square) : Prop :=
  (∃ w ≠ 0, ∀ Y ∈ colBlock w, squarePair x Y = 0 ∧ squarePair y Y = 0) ∨
  (∃ t ≠ 0, ∀ Y ∈ rowCut t, squarePair x Y = 0 ∧ squarePair y Y = 0)

private abbrev Cell := Fin 3 × Fin 3

private def unitAt (p : Cell) : Square := fun i j => if (i, j) = p then 1 else 0

private lemma pair_unitAt (a : Square) (i j : Fin 3) : squarePair a (unitAt (i, j)) = a i j := by
  simp [squarePair, unitAt, ite_and, mul_ite]

private def coefficients : Module.Dual K Square →ₗ[K] Square where
  toFun f i j := f (unitAt (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma coefficients_pair (f : Module.Dual K Square) (Y : Square) :
    squarePair (coefficients f) Y = f Y := by
  have he : Y = ∑ i, ∑ j, Y i j • unitAt (i, j) := by
    ext r s
    simp [Finset.sum_apply, unitAt, ite_and, mul_ite]
  conv_rhs => rw [he]
  simp [squarePair, coefficients, map_sum, mul_comm]

private lemma bit_cases (a : K) : a = 0 ∨ a = 1 :=
  eq_zero_or_one_of_sq_eq_self (ZMod.pow_card a)

/-- Pad a binary basis to two vectors, using a zero second vector in codimension one. -/
private lemma annihilator_cover (W : Submodule K Square) (hw : 7 ≤ Module.finrank K W) :
    ∃ x y : Square, (8 ≤ Module.finrank K W → y = 0) ∧
      ∀ f ∈ W.dualAnnihilator, coefficients f = 0 ∨ coefficients f = x ∨
        coefficients f = y ∨ coefficients f = x + y := by
  let D := W.dualAnnihilator
  have hdim : Module.finrank K W + Module.finrank K D = 9 := by
    rw [Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_pi_fintype]
    simp [Vec]
  let g := coefficients.comp D.subtype
  rcases (show Module.finrank K D = 0 ∨ Module.finrank K D = 1 ∨
      Module.finrank K D = 2 by omega) with h | h | h
  · refine ⟨0, 0, fun _ => rfl, ?_⟩
    intro f hf
    have : D = ⊥ := Submodule.finrank_eq_zero.mp h
    change f ∈ D at hf
    rw [this, Submodule.mem_bot] at hf
    simp [hf]
  · let b := Module.finBasisOfFinrankEq K D h
    refine ⟨g (b 0), 0, fun _ => rfl, ?_⟩
    intro f hf
    let z : D := ⟨f, hf⟩
    change g z = 0 ∨ g z = g (b 0) ∨ g z = 0 ∨ g z = g (b 0) + 0
    have he := congrArg g (b.sum_repr z).symm
    rw [Fin.sum_univ_one] at he
    rcases bit_cases (b.repr z 0) with h0 | h0
    · exact Or.inl (by simpa only [h0, zero_smul, map_zero] using he)
    · exact Or.inr (Or.inl (by simpa only [h0, one_smul] using he))
  · let b := Module.finBasisOfFinrankEq K D h
    refine ⟨g (b 0), g (b 1), by omega, ?_⟩
    intro f hf
    let z : D := ⟨f, hf⟩
    change g z = 0 ∨ g z = g (b 0) ∨ g z = g (b 1) ∨ g z = g (b 0) + g (b 1)
    have he := congrArg g (b.sum_repr z).symm
    rw [Fin.sum_univ_two, map_add] at he
    rcases bit_cases (b.repr z 0) with h0 | h0 <;>
      rcases bit_cases (b.repr z 1) with h1 | h1 <;>
      simp only [h0, h1, zero_smul, one_smul, map_zero, zero_add, add_zero] at he
    · exact Or.inl he
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inr he))

/-- With the outer inputs fixed, the residual is a functional on the restricted input. -/
private def residual (A : Labels) (B C : SC) (J : Slots) (X Z : Square) :
    Module.Dual K Square where
  toFun Y := cubeTensor X Y Z - ∑ s ∈ J, squarePair (A s) X * B Y s * C Z s
  map_add' Y Y' := by
    simp only [cubeTensor, map_add, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    abel
  map_smul' t Y := by
    simp [cubeTensor, mul_sub, mul_left_comm, mul_assoc, ← Finset.mul_sum]

private lemma rotated_units (i j j' k k' i' : Fin 3) :
    cubeTensor (unitAt (k', i')) (unitAt (i, j)) (unitAt (k, j')) =
      if j = j' ∧ k = k' ∧ i = i' then 1 else 0 := by
  simp only [cubeTensor, mul_assoc, ← Finset.mul_sum]
  simp [unitAt, mul_ite, ite_and, eq_comm]

private lemma sum_unit_pairs (f : Cell × Cell → K) (i j k l : Fin 3) :
    (∑ q, f q * unitAt q.1 i j * unitAt q.2 k l) = f ((i, j), (k, l)) := by
  rw [Fintype.sum_prod_type]
  simp [unitAt, mul_ite]

/-- Rotate the factors to right input, transposed output, left input. One correction
per pair of outer matrix units completes the cube, with all corrections in the annihilator. -/
private lemma count_minor {A : Labels} {B C : SC} {J : Slots} {W : Submodule K Square}
    (hm : CubeMinor A B C J W) {x y : Square} {m : ℕ} (hc : CubeCount x y m)
    (hcover : ∀ f ∈ W.dualAnnihilator, coefficients f = 0 ∨ coefficients f = x ∨
      coefficients f = y ∨ coefficients f = x + y) : m ≤ J.card := by
  classical
  let R (q : Cell × Cell) := residual A B C J (unitAt q.2) (unitAt (q.1.2, q.1.1))
  have hR (q : Cell × Cell) : R q ∈ W.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro Y hY
    exact sub_eq_zero.mpr (hm _ Y hY _).symm
  let T := ↥J ⊕ (Cell × Cell)
  let a : T → Square := Sum.elim (fun s i j => B (unitAt (i, j)) s) (fun q => coefficients (R q))
  let b : T → Square := Sum.elim (fun s j k => C (unitAt (k, j)) s) (fun q => unitAt q.1)
  let c : T → Square := Sum.elim (fun s => A s) (fun q => unitAt q.2)
  let e := (Fintype.equivFin T).symm
  have heq : CubeEq (a ∘ e) (b ∘ e) (c ∘ e) := by
    intro i j j' k k' i'
    let term (s : T) := a s i j * b s j' k * c s k' i'
    change (∑ s, term (e s)) = _
    rw [e.sum_comp term, Fintype.sum_sum_type]
    have hleft : (∑ s : J, term (Sum.inl s)) =
        ∑ s ∈ J, squarePair (A s) (unitAt (k', i')) * B (unitAt (i, j)) s *
          C (unitAt (k, j')) s := by
      rw [← Finset.sum_coe_sort J]
      apply Finset.sum_congr rfl
      intro s _
      rw [pair_unitAt]
      exact (mul_rotate _ _ _).symm
    have hright : (∑ q : Cell × Cell, term (Sum.inr q)) =
        R ((j', k), (k', i')) (unitAt (i, j)) := by
      exact sum_unit_pairs (fun q => R q (unitAt (i, j))) j' k k' i'
    rw [hleft, hright, ← rotated_units]
    exact add_sub_cancel _ _
  let outside (z : Square) := z ≠ 0 ∧ z ≠ x ∧ z ≠ y ∧ z ≠ x + y
  have hnone (q : Cell × Cell) : ¬ outside (a (Sum.inr q)) := by
    change ¬ outside (coefficients (R q))
    rcases hcover _ (hR q) with h | h | h | h <;> simp [outside, h]
  have hl := hc _ _ _ _ heq
  rw [Finset.card_filter] at hl
  change m ≤ ∑ s, if outside (a (e s)) then 1 else 0 at hl
  rw [e.sum_comp (fun s => if outside (a s) then 1 else 0), Fintype.sum_sum_type] at hl
  simp only [hnone, ↓reduceIte, Finset.sum_const_zero, add_zero] at hl
  rw [← Finset.card_filter] at hl
  apply hl.trans
  simpa using Finset.card_filter_le (Finset.univ : Finset J) (fun s => outside (a (Sum.inl s)))

theorem point_of_count (h : ∀ x, CubeCount x 0 21) : CubePoint := by
  intro A B C J W hw hm
  obtain ⟨x, y, hy, hcover⟩ := annihilator_cover W (by omega)
  rw [hy hw] at hcover
  exact count_minor hm (h x) hcover

/-- A count on a specified cube plane bounds formulas on its annihilator. -/
theorem cube_minor_of_plane_count {x y : Square} {m : ℕ} (hc : CubeCount x y m)
    {A : Labels} {B C : SC} {J : Slots} {W : Submodule K Square}
    (hW : ∀ Y, squarePair x Y = 0 → squarePair y Y = 0 → Y ∈ W)
    (hm : CubeMinor A B C J W) : m ≤ J.card := by
  let F : Square →ₗ[K] K × K :=
    { toFun := fun Y => (squarePair x Y, squarePair y Y)
      map_add' := by intro Y Z; ext <;> simp [squarePair, mul_add, Finset.sum_add_distrib]
      map_smul' := by intro a Y; ext <;> simp [squarePair, mul_left_comm, Finset.mul_sum] }
  apply count_minor hm hc
  intro f hf
  have hk : LinearMap.ker F ≤ W := fun Y hY =>
    hW Y (congrArg Prod.fst (show F Y = 0 from hY)) (congrArg Prod.snd (show F Y = 0 from hY))
  have hf' : f ∈ LinearMap.range F.dualMap := by
    rw [F.range_dualMap_eq_dualAnnihilator_ker]
    exact Submodule.dualAnnihilator_anti hk hf
  obtain ⟨g, rfl⟩ := hf'
  have he : coefficients (F.dualMap g) = g (1, 0) • x + g (0, 1) • y := by
    funext i j
    change g (squarePair x (unitAt (i, j)), squarePair y (unitAt (i, j))) =
      g (1, 0) * x i j + g (0, 1) * y i j
    rw [pair_unitAt, pair_unitAt,
      show (x i j, y i j) = x i j • ((1, 0) : K × K) + y i j • ((0, 1) : K × K) by simp]
    simp only [map_add, map_smul, smul_eq_mul, mul_comm]
  rw [he]
  rcases bit_cases (g (1, 0)) with h | h <;>
    rcases bit_cases (g (0, 1)) with h' | h' <;> simp [h, h']

theorem planes_of_count (h : ∀ x y, CubeCount x y 19 ∨ Aligned x y) : CubePlanes := by
  intro A B C J W hw hm hj
  obtain ⟨x, y, _, hcover⟩ := annihilator_cover W hw
  rcases h x y with hc | ha
  · have := count_minor hm hc hcover
    omega
  have hin (Y : Square) (hz : squarePair x Y = 0 ∧ squarePair y Y = 0) : Y ∈ W := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W Y).mp
    intro f hf
    rw [← coefficients_pair]
    rcases hcover f hf with he | he | he | he <;> rw [he]
    · simp [squarePair]
    · exact hz.1
    · exact hz.2
    · have he : squarePair (x + y) Y = squarePair x Y + squarePair y Y := by
        simp [squarePair, add_mul, Finset.sum_add_distrib]
      rw [he, hz.1, hz.2, add_zero]
  rcases ha with ⟨w, hn, hblock⟩ | ⟨t, hn, hblock⟩
  · exact Or.inl ⟨w, hn, fun Y hY => hin Y (hblock Y hY)⟩
  · exact Or.inr ⟨t, hn, fun Y hY => hin Y (hblock Y hY)⟩

end Lower28
