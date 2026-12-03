module
public import Lower28.RowChart
public import Lower28.ThinSplit
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Splitting the left labels of a full two-row minor

The ambient matrix indices are triples `(v, u, w)` of sizes 2, 3 and 4.
The split column of a dyad `d tᵀ` has entries `d v * B u w`. Its split
row has entries `t u * C w v`, with the output factor in trace order.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Lower28.RowSplit

/-- The physical right factor, read on the matrix units of the right input. -/
def bMatrix (B : Code) (i : Fin 27) : Matrix (Fin 3) (Fin 4) K :=
  fun u w => B (Matrix.single u w 1) i

/-- The physical output factor in trace order, with width first and row second. -/
def cMatrix (C : RowOutput →ₗ[K] Word) (i : Fin 27) : Matrix (Fin 4) (Fin 2) K :=
  fun w v => C (Matrix.single v w 1) i

/-- The transposed left label is a thin label. Its thin rank test asks
whether the columns of the original left label span the two-space. -/
abbrev rankTwo (a : RowBox) : Prop := high (Matrix.of a)ᵀ

theorem rankTwo_iff_rank (a : RowBox) : rankTwo a ↔ (Matrix.of a).rank = 2 := by
  change Function.Surjective (Matrix.of a)ᵀ.vecMulLinear ↔ _
  rw [Matrix.vecMulLinear_transpose, ← LinearMap.range_eq_top]
  change _ ↔ Module.finrank K (LinearMap.range (Matrix.of a).mulVecLin) = 2
  have hd : Module.finrank K Bit2 = 2 := Module.finrank_fin_fun K
  constructor
  · intro h
    rw [h, finrank_top, hd]
  · intro h
    exact Submodule.eq_top_of_finrank_eq (h.trans hd.symm)

/-- Active slots whose physical left matrix has rank two, counted with multiplicity. -/
def rankTwoSlots (A : RowLabels) (J : Slots) : Slots :=
  heavy (fun i => (Matrix.of (A i))ᵀ) J

@[simp] theorem mem_rankTwoSlots {A : RowLabels} {J : Slots} {i : Fin 27} :
    i ∈ rankTwoSlots A J ↔ i ∈ J ∧ (Matrix.of (A i)).rank = 2 :=
  Finset.mem_filter.trans (and_congr_right fun _ => rankTwo_iff_rank _)

/-- Use the two standard left columns at a rank-two slot and coordinate zero
for the single dyad at every other slot. -/
def directions (a : RowBox) : Finset (Fin 2) :=
  if rankTwo a then Finset.univ else {0}

def leftFactor (a : RowBox) (r : Fin 2) : Bit2 :=
  if rankTwo a then Pi.single r 1 else fun v => if a v = 0 then 0 else 1

def innerFactor (a : RowBox) (r : Fin 2) : Vec :=
  if rankTwo a then a r else if a 0 = 0 then a 1 else a 0

private theorem low_rows : ∀ a : RowBox, ¬ rankTwo a → a 0 = 0 ∨ a 1 = 0 ∨ a 0 = a 1 := by
  decide +kernel

/-- Each physical left label is the sum of its chosen dyads. -/
theorem sum_factors (a : RowBox) (v : Fin 2) (u : Fin 3) :
    (∑ r ∈ directions a, leftFactor a r v * innerFactor a r u) = a v u := by
  by_cases h : rankTwo a
  · simp [directions, leftFactor, innerFactor, h, Pi.single_apply, ite_mul]
  · simp only [directions, leftFactor, innerFactor, if_neg h, Finset.sum_singleton]
    rcases low_rows a h with hz | hz | he
    · by_cases h₁ : a 1 = 0 <;> fin_cases v <;> simp [hz, h₁]
    · by_cases h₀ : a 0 = 0 <;> fin_cases v <;> simp [hz, h₀]
    · by_cases h₁ : a 1 = 0 <;> fin_cases v <;> simp [he, h₁]

abbrev Ambient := Fin 2 × Fin 3 × Fin 4

/-- A split coordinate consists of its original slot and its dyad index. -/
abbrev Coord (A : RowLabels) (J : Slots) := (i : ↥J) × ↥(directions (A i))

@[simp] theorem card_coord (A : RowLabels) (J : Slots) :
    Fintype.card (Coord A J) = J.card + (rankTwoSlots A J).card := by
  rw [Fintype.card_sigma]
  have hc (a : RowBox) : Fintype.card ↥(directions a) = 1 + if rankTwo a then 1 else 0 := by
    by_cases h : rankTwo a <;> simp [directions, h]
  simp_rw [hc]
  rw [Finset.sum_coe_sort J (fun i => 1 + if rankTwo (A i) then 1 else 0)]
  simp [rankTwoSlots, heavy, Finset.sum_add_distrib]

/-- Split columns in ambient coordinate order `(v, u, w)`. -/
def columns (A : RowLabels) (B : Code) (J : Slots) : Matrix Ambient (Coord A J) K :=
  fun x p => leftFactor (A p.1) p.2 x.1 * bMatrix B p.1 x.2.1 x.2.2

/-- Split rows in the same ambient coordinate order. -/
def rows (A : RowLabels) (C : RowOutput →ₗ[K] Word) (J : Slots) :
    Matrix (Coord A J) Ambient K :=
  fun p x => innerFactor (A p.1) p.2 x.2.1 * cMatrix C p.1 x.2.2 x.1

variable {A : RowLabels} {B : Code} {C : RowOutput →ₗ[K] Word} {J : Slots}

/-- Physical coefficients of the full two-row multiplication tensor. -/
theorem coefficients (h : RowMinor A B C J ⊤)
    (v v' : Fin 2) (u u' : Fin 3) (w w' : Fin 4) :
    (∑ i ∈ J, A i v u' * bMatrix B i u w * cMatrix C i w' v') =
      if v = v' ∧ u = u' ∧ w = w' then 1 else 0 := by
  have e := h (Matrix.single v u' 1) Submodule.mem_top (Matrix.single u w 1)
    (Matrix.single v' w' 1)
  have pair (a : RowBox) : rowPair a (Matrix.single v u' 1) = a v u' := by
    change (∑ r, ∑ t, a r t * Matrix.single v u' (1 : K) r t) = _
    simp [Matrix.single_apply, mul_ite, ite_and]
  simp only [pair] at e
  refine e.trans ?_
  by_cases hv : v = v' <;> by_cases hu : u = u' <;> by_cases hw : w = w' <;>
    simp [rowTensor, Matrix.single_apply, ite_and, mul_ite, hv, hu, hw, eq_comm]

/-- The split columns times the split rows give the identity in dimension 24. -/
theorem split_identity (h : RowMinor A B C J ⊤) :
    columns A B J * rows A C J = 1 := by
  ext ⟨v, u, w⟩ ⟨v', u', w'⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  calc
    _ = ∑ i : J, A i v u' * bMatrix B i u w * cMatrix C i w' v' := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sum_factors (A i) v u', ← Finset.sum_coe_sort (directions (A i))]
      simp only [columns, rows, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring
    _ = _ := by
      rw [Finset.sum_coe_sort J (fun i => A i v u' * bMatrix B i u w * cMatrix C i w' v')]
      simpa only [Matrix.one_apply, Prod.mk.injEq] using coefficients h v v' u u' w w'

/-- The split has one column for each active slot and one extra for each
rank-two left label. These columns span the entire 24-dimensional space. -/
theorem split_bound (h : RowMinor A B C J ⊤) :
    24 ≤ J.card + (rankTwoSlots A J).card := by
  have hr := (Matrix.rank_mul_le_left (columns A B J) (rows A C J)).trans
    (columns A B J).rank_le_card_width
  rw [split_identity h, Matrix.rank_one, card_coord] at hr
  simpa [Ambient] using hr

theorem four_le_rankTwoSlots (h : RowMinor A B C J ⊤) (h20 : J.card = 20) :
    4 ≤ (rankTwoSlots A J).card := by
  have := split_bound h
  omega

/-- At equality the physical split rows and columns are dual bases. -/
theorem dual_identity (h : RowMinor A B C J ⊤)
    (ht : J.card + (rankTwoSlots A J).card = 24) :
    rows A C J * columns A B J = 1 := by
  have hc : Fintype.card Ambient = Fintype.card (Coord A J) := by
    rw [card_coord, ht]
    decide
  exact (Matrix.mul_eq_one_comm_of_card_eq Ambient (Coord A J) K hc).mp (split_identity h)

private theorem row_mul_column (p q : Coord A J) :
    (rows A C J * columns A B J) p q =
      innerFactor (A p.1) p.2 ⬝ᵥ
        (bMatrix B q.1 *ᵥ (cMatrix C p.1 *ᵥ leftFactor (A q.1) q.2)) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  simp only [rows, columns, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc,
    mul_comm, mul_left_comm]

/-- Pair any split row `(i,r)` with any split column `(j,s)` using only
their physical factors. This includes the one-dimensional slots. -/
theorem dual_coordinate (h : RowMinor A B C J ⊤)
    (ht : J.card + (rankTwoSlots A J).card = 24)
    {i j : Fin 27} (hi : i ∈ J) (hj : j ∈ J) {r s : Fin 2}
    (hr : r ∈ directions (A i)) (hs : s ∈ directions (A j)) :
    innerFactor (A i) r ⬝ᵥ (bMatrix B j *ᵥ (cMatrix C i *ᵥ leftFactor (A j) s)) =
      if i = j ∧ r = s then 1 else 0 := by
  let p : Coord A J := ⟨⟨i, hi⟩, ⟨r, hr⟩⟩
  let q : Coord A J := ⟨⟨j, hj⟩, ⟨s, hs⟩⟩
  have hpq : p = q ↔ i = j ∧ r = s := by
    constructor
    · intro e
      exact ⟨congrArg (fun k : Coord A J => k.1.val) e,
        congrArg (fun k : Coord A J => k.2.val) e⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  calc
    _ = (rows A C J * columns A B J) p q := (row_mul_column p q).symm
    _ = _ := by rw [dual_identity h ht, Matrix.one_apply]; simp only [hpq]

/-- At two rank-two slots the four coordinate pairings give the physical
matrix equation `Aᵢ Bⱼ Cᵢ = δᵢⱼ I₂`. -/
theorem rankTwo_product (h : RowMinor A B C J ⊤)
    (ht : J.card + (rankTwoSlots A J).card = 24)
    {i j : Fin 27} (hi : i ∈ J) (hj : j ∈ J)
    (hir : (Matrix.of (A i)).rank = 2) (hjr : (Matrix.of (A j)).rank = 2) :
    Matrix.of (A i) * bMatrix B j * cMatrix C i = if i = j then 1 else 0 := by
  have hi₂ := (rankTwo_iff_rank _).mpr hir
  have hj₂ := (rankTwo_iff_rank _).mpr hjr
  ext r s
  have e := dual_coordinate h ht hi hj (r := r) (s := s)
    (by simp [directions, hi₂]) (by simp [directions, hj₂])
  simp only [innerFactor, if_pos hi₂, leftFactor, if_pos hj₂, Matrix.mulVec_single_one] at e
  rw [Matrix.mul_assoc]
  calc
    _ = A i r ⬝ᵥ (bMatrix B j *ᵥ (cMatrix C i).col s) := rfl
    _ = _ := e.trans (by by_cases hij : i = j <;> simp [hij, Matrix.one_apply])

/-- At equality, the diagonal pairing excludes a zero label in any active slot. -/
theorem rank_one_iff (h : RowMinor A B C J ⊤) (ht : J.card + (rankTwoSlots A J).card = 24)
    {i : Fin 27} (hi : i ∈ J) : (Matrix.of (A i)).rank = 1 ↔ i ∉ rankTwoSlots A J := by
  constructor
  · intro h₁ hm
    have h₂ := (mem_rankTwoSlots.mp hm).2
    omega
  · intro hm
    have h₂ : (Matrix.of (A i)).rank ≠ 2 := fun e => hm (mem_rankTwoSlots.mpr ⟨hi, e⟩)
    have hl : ¬ rankTwo (A i) := fun e => h₂ ((rankTwo_iff_rank _).mp e)
    have hd : 0 ∈ directions (A i) := by simp [directions, hl]
    have e := dual_coordinate h ht hi hi hd hd
    have h₀ : (Matrix.of (A i)).rank ≠ 0 := by
      intro hr
      have hz : (Matrix.of (A i)).mulVecLin = 0 :=
        LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr)
      have ha : Matrix.of (A i) = 0 := by
        apply Matrix.toLin'.injective
        simpa only [map_zero, Matrix.toLin'_apply'] using hz
      change A i = 0 at ha
      simp [innerFactor, ha] at e
    have := (Matrix.of (A i)).rank_le_height
    omega

/-- A twenty-slot formula attaining the split bound has four rank-two and
sixteen rank-one left labels. -/
theorem rank_profile_twenty (h : RowMinor A B C J ⊤) (h20 : J.card = 20)
    (ht : J.card + (rankTwoSlots A J).card = 24) :
    (rankTwoSlots A J).card = 4 ∧ (J.filter fun i => (Matrix.of (A i)).rank = 1).card = 16 := by
  have hsub : rankTwoSlots A J ⊆ J := Finset.filter_subset _ _
  rw [Finset.filter_congr (fun i hi => rank_one_iff h ht (i := i) hi),
    Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset hsub]
  omega

end Lower28.RowSplit
