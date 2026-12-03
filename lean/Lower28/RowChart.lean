module
public import Lower28.Minors
public import Mathlib.Data.Matrix.Bilinear

@[expose] public section

open scoped BigOperators Matrix

namespace Lower28

abbrev RowBox := Fin 2 → Vec
abbrev RowOutput := Fin 2 → Wide
abbrev RowLabels := Fin 27 → RowBox

def rowPair (a : RowBox) : RowBox →ₗ[K] K where
  toFun X := ∑ r, ∑ t, a r t * X r t
  map_add' X Y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
      mul_left_comm (a _ _) c]

def rowHyperplane (a : RowBox) : Submodule K RowBox := LinearMap.ker (rowPair a)

def rowTensor (X : RowBox) (Y : Rect) (Z : RowOutput) : K :=
  ∑ r, ∑ t, ∑ k, X r t * Y t k * Z r k

/-- The two-row product with a restriction on its left input. -/
def RowMinor (A : RowLabels) (B : Code) (C : RowOutput →ₗ[K] Word) (J : Slots)
    (W : Submodule K RowBox) : Prop :=
  ∀ X ∈ W, ∀ (Y : Rect) (Z : RowOutput),
    ∑ s ∈ J, rowPair (A s) X * B Y s * C Z s = rowTensor X Y Z

def RowFull : Prop :=
  ∀ (A : RowLabels) (B : Code) (C : RowOutput →ₗ[K] Word) (J : Slots),
    lineOne B → RowMinor A B C J ⊤ → 21 ≤ J.card

def RowPoint : Prop :=
  ∀ (A : RowLabels) (B : Code) (C : RowOutput →ₗ[K] Word) (J : Slots)
    (a : RowBox), a ≠ 0 → lineOne B → RowMinor A B C J (rowHyperplane a) → 19 ≤ J.card

theorem finrank_rowBox : Module.finrank K RowBox = 6 := by
  rw [Module.finrank_pi_fintype]
  simp [Vec]

private theorem rowPair_single (a : RowBox) (r : Fin 2) (t : Fin 3) :
    rowPair a (Matrix.single r t 1) = a r t := by
  change (∑ i, ∑ j, a i j * Matrix.single r t (1 : K) i j) = _
  simp [Matrix.single_apply, mul_ite, ite_and]

theorem finrank_rowHyperplane {a : RowBox} (ha : a ≠ 0) :
    Module.finrank K (rowHyperplane a) = 5 := by
  have hpair : rowPair a ≠ 0 := by
    intro h
    apply ha
    funext r t
    rw [← rowPair_single a r t, h]
    rfl
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hpair
  change Module.finrank K (rowHyperplane a) + 1 = Module.finrank K RowBox at hd
  rw [finrank_rowBox] at hd
  omega

private theorem exists_rowPair (f : RowBox →ₗ[K] K) : ∃ a, rowPair a = f := by
  let unit (r : Fin 2) (t : Fin 3) : RowBox := Matrix.single r t 1
  refine ⟨fun r t => f (unit r t), LinearMap.ext fun X => ?_⟩
  have hX : (∑ r, ∑ t, X r t • unit r t) = X := by
    change (∑ r, ∑ t, X r t • Matrix.single r t (1 : K)) = Matrix.of X
    simpa [Matrix.smul_single] using Matrix.sum_sum_single X
  change (∑ r, ∑ t, f (unit r t) * X r t) = f X
  conv_rhs => rw [← hX]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

theorem eq_rowHyperplane_of_finrank {W : Submodule K RowBox}
    (hW : Module.finrank K W = 5) : ∃ a : RowBox, a ≠ 0 ∧ W = rowHyperplane a := by
  have hlt : W < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    rw [h, finrank_top, finrank_rowBox] at hW
    omega
  obtain ⟨f, hf, hle⟩ := W.exists_le_ker_of_lt_top hlt
  obtain ⟨a, rfl⟩ := exists_rowPair f
  have ha : a ≠ 0 := by
    rintro rfl
    apply hf
    ext X
    simp [rowPair]
  exact ⟨a, ha, Submodule.eq_of_le_of_finrank_eq hle (hW.trans (finrank_rowHyperplane ha).symm)⟩

/-- A basis of the row cut on each column and ambient representatives of its dual. -/
structure RowChart (u : Vec) where
  ne_zero : u ≠ 0
  w : Fin 2 → Vec
  y : Fin 2 → Vec
  orthogonal : ∀ r, dotProduct (w r) u = 0
  dual : ∀ r s, dotProduct (w r) (y s) = if r = s then 1 else 0

namespace RowChart

variable {u : Vec}

def ofPivot (p : Fin 3) (hp : u p ≠ 0) : RowChart u where
  ne_zero h := hp (congrFun h p)
  w r := Pi.single (p.succAbove r) 1 - Pi.single p (u (p.succAbove r) / u p)
  y r := Pi.single (p.succAbove r) 1
  orthogonal r := by simp [div_mul_cancel₀ _ hp]
  dual r s := by simp [Pi.single_apply, eq_comm]

theorem nonempty (hu : u ≠ 0) : Nonempty (RowChart u) := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hu
  exact ⟨ofPivot p hp⟩

variable (e : RowChart u)

def input : RowBox →ₗ[K] Square := mulLeftLinearMap (Fin 3) K (Matrix.of e.w)ᵀ

def output : RowOutput →ₗ[K] Rect := mulLeftLinearMap (Fin 4) K (Matrix.of e.y)ᵀ

def readOutput : Rect →ₗ[K] RowOutput := mulLeftLinearMap (Fin 4) K (Matrix.of e.w)

def labels (A : Labels) : RowLabels := fun s => Matrix.of e.w * Matrix.of (A s)

private theorem basis_mul_dual : Matrix.of e.w * (Matrix.of e.y)ᵀ = 1 := by
  ext r s
  change dotProduct (e.w r) (e.y s) = (1 : Matrix (Fin 2) (Fin 2) K) r s
  simpa [Matrix.one_apply] using e.dual r s

private theorem read_embed {n : Type} (Z : Matrix (Fin 2) n K) :
    Matrix.of e.w * ((Matrix.of e.y)ᵀ * Z) = Z := by
  rw [← Matrix.mul_assoc, e.basis_mul_dual, Matrix.one_mul]

theorem readOutput_output (Z : RowOutput) : e.readOutput (e.output Z) = Z :=
  e.read_embed (Matrix.of Z)

theorem input_injective : Function.Injective e.input := by
  have hdual := congrArg Matrix.transpose e.basis_mul_dual
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at hdual
  have hread (X : RowBox) : Matrix.of e.y * Matrix.of (e.input X) = Matrix.of X := by
    change Matrix.of e.y * ((Matrix.of e.w)ᵀ * Matrix.of X) = Matrix.of X
    rw [← Matrix.mul_assoc, hdual, Matrix.one_mul]
  intro X X' h
  change Matrix.of X = Matrix.of X'
  rw [← hread X, ← hread X', h]

theorem range_input : LinearMap.range e.input = rowCut u := by
  have hle : LinearMap.range e.input ≤ rowCut u := by
    rintro _ ⟨X, rfl⟩
    intro t
    change dotProduct u ((Matrix.of e.w)ᵀ *ᵥ fun r => X r t) = 0
    have hw : (Matrix.of e.w) *ᵥ u = 0 := funext e.orthogonal
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hw, zero_dotProduct]
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [LinearMap.finrank_range_of_inj e.input_injective, finrank_rowBox, dim_rowCut e.ne_zero]

theorem pair_input (a : Square) (X : RowBox) :
    squarePair a (e.input X) = rowPair (Matrix.of e.w * Matrix.of a) X := by
  change (∑ j, ∑ t, a j t * e.input X j t) =
    ∑ r, ∑ t, (Matrix.of e.w * Matrix.of a) r t * X r t
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  change dotProduct (fun j => a j t) ((Matrix.of e.w)ᵀ *ᵥ fun r => X r t) =
    dotProduct ((Matrix.of e.w) *ᵥ fun j => a j t) (fun r => X r t)
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem tensor_eq (X : RowBox) (Y Z : Rect) :
    tensor (e.input X) Y Z = rowTensor X Y (e.readOutput Z) := by
  simp only [tensor, rowTensor]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [mul_right_comm _ (Y t k), ← Finset.sum_mul]
  congr 1
  change dotProduct ((Matrix.of e.w)ᵀ *ᵥ fun r => X r t) (fun j => Z j k) =
    dotProduct (fun r => X r t) ((Matrix.of e.w) *ᵥ fun j => Z j k)
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

def pullback (U : Submodule K Square) : Submodule K RowBox := U.comap e.input

theorem finrank_pullback {U : Submodule K Square} (hU : U ≤ rowCut u) :
    Module.finrank K (e.pullback U) = Module.finrank K U := by
  have hr : U ≤ LinearMap.range e.input := e.range_input.symm ▸ hU
  unfold pullback
  rw [(Submodule.equivMapOfInjective e.input e.input_injective (U.comap e.input)).finrank_eq,
    Submodule.map_comap_eq_self hr]

theorem minor {A : Labels} {B C : Code} {J : Slots} {U : Submodule K Square}
    (hm : Minor A B C J U ⊤) :
    RowMinor (e.labels A) B (C.comp e.output) J (e.pullback U) := by
  intro X hX Y Z
  simpa only [labels, e.pair_input, e.tensor_eq, e.readOutput_output, LinearMap.comp_apply] using
    hm (e.input X) hX Y (Submodule.mem_top) (e.output Z)

private theorem lift_minor {A : RowLabels} {B : Code} {C : RowOutput →ₗ[K] Word}
    {J : Slots} {W : Submodule K RowBox} (hm : RowMinor A B C J W) :
    Minor (fun s => (Matrix.of e.y)ᵀ * Matrix.of (A s)) B (C.comp e.readOutput) J
      (W.map e.input) ⊤ := by
  rintro _ ⟨X, hX, rfl⟩ Y _ Z
  have hA (s : Fin 27) : Matrix.of e.w * Matrix.of ((Matrix.of e.y)ᵀ * Matrix.of (A s)) =
      Matrix.of (A s) := e.read_embed (Matrix.of (A s))
  simpa only [e.pair_input, hA, e.tensor_eq, LinearMap.comp_apply] using
    hm X hX Y (e.readOutput Z)

end RowChart

/-- The marked full-box and hyperplane bounds suffice for every row cut. -/
theorem row_bounds_of_box (hfull : RowFull) (hpoint : RowPoint) : RowBounds := by
  intro A B C J u hu U hU hb hm
  obtain ⟨e⟩ := RowChart.nonempty hu
  have hd := e.finrank_pullback hU
  have hm' := e.minor hm
  have full (h6 : 6 ≤ Module.finrank K (e.pullback U)) : 21 ≤ J.card := by
    have htop : e.pullback U = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm (e.pullback U).finrank_le (by rwa [finrank_rowBox]))
    exact hfull _ B _ J hb (htop ▸ hm')
  refine ⟨fun h6 => full (hd.symm ▸ h6), fun h5 => ?_⟩
  by_cases h6 : 6 ≤ Module.finrank K (e.pullback U)
  · exact (show 19 ≤ 21 by omega).trans (full h6)
  · obtain ⟨a, ha, he⟩ := eq_rowHyperplane_of_finrank (W := e.pullback U) (by omega)
    exact hpoint _ B _ J a ha hb (he ▸ hm')

private theorem row_card_bounds (h : RowBounds) {A : RowLabels} {B : Code}
    {C : RowOutput →ₗ[K] Word} {J : Slots} {W : Submodule K RowBox}
    (hb : lineOne B) (hm : RowMinor A B C J W) :
    (6 ≤ Module.finrank K W → 21 ≤ J.card) ∧ (5 ≤ Module.finrank K W → 19 ≤ J.card) := by
  let u : Vec := Pi.single 0 1
  have hp : u 0 ≠ 0 := by simp [u]
  let e := RowChart.ofPivot 0 hp
  have hU : W.map e.input ≤ rowCut u := e.range_input ▸ LinearMap.map_le_range
  have hd := (Submodule.equivMapOfInjective e.input e.input_injective W).finrank_eq
  simpa only [← hd] using h _ B _ J u e.ne_zero _ hU hb (e.lift_minor hm)

/-- Normalize `RowBounds` to the full coordinate box and the kernels of its
nonzero coordinate pairings, using the original right code and slot set. -/
theorem row_bounds_iff : RowBounds ↔ RowFull ∧ RowPoint := by
  constructor
  · intro h
    constructor
    · intro A B C J hb hm
      exact (row_card_bounds h hb hm).1 (by rw [finrank_top, finrank_rowBox])
    · intro A B C J a ha hb hm
      exact (row_card_bounds h hb hm).2 (by rw [finrank_rowHyperplane ha])
  · exact fun ⟨hfull, hpoint⟩ => row_bounds_of_box hfull hpoint

end Lower28
