module
public import Lower28.Minors

@[expose] public section

open scoped BigOperators

namespace Lower28

/-- The coefficient convention of `Top.RankGe23` and `RootSound.IsDecomp`.
The output factor uses trace order. -/
def Cube23 : Prop :=
  ∀ (n : ℕ) (a b c : Fin n → Square),
    (∀ (i j j' k k' i' : Fin 3),
      ∑ s, a s i j * b s j' k * c s k' i' = if j = j' ∧ k = k' ∧ i = i' then 1 else 0) →
    23 ≤ n

/-- The square product in the output order used by `Minor`. -/
def cubeTensor (X Y Z : Square) : K :=
  ∑ i, ∑ j, ∑ k, X i j * Y j k * Z i k

/-- A square product with its right input restricted to W. Retaining the
original labels and slots allows restrictions on A to pass through the chart. -/
def CubeMinor (A : Labels) (B C : Square →ₗ[K] Word) (J : Slots)
    (W : Submodule K Square) : Prop :=
  ∀ (X Y : Square), Y ∈ W → ∀ Z : Square,
    ∑ s ∈ J, squarePair (A s) X * B Y s * C Z s = cubeTensor X Y Z

private theorem square_finrank : Module.finrank K Square = 9 := by
  rw [Module.finrank_pi_fintype]
  simp [Vec]

/-- A basis of the width hyperplane and ambient representatives of its dual. -/
structure CubeChart (v : Wide) where
  ne_zero : v ≠ 0
  w : Fin 3 → Wide
  y : Fin 3 → Wide
  orthogonal : ∀ k, dotProduct (w k) v = 0
  dual : ∀ k l, dotProduct (w k) (y l) = if k = l then 1 else 0

namespace CubeChart

variable {v : Wide}

/-- The three free coordinates read off the coefficients. The pivot
coordinate enforces orthogonality to v. -/
def ofPivot (p : Fin 4) (hp : v p ≠ 0) : CubeChart v where
  ne_zero h := hp (congrFun h p)
  w k := Pi.single (p.succAbove k) 1 - Pi.single p (v (p.succAbove k) / v p)
  y k := Pi.single (p.succAbove k) 1
  orthogonal k := by simp [div_mul_cancel₀ _ hp]
  dual k l := by simp [Pi.single_apply, eq_comm]

theorem nonempty (hv : v ≠ 0) : Nonempty (CubeChart v) := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hv
  exact ⟨ofPivot p hp⟩

variable (e : CubeChart v)

def input : Square →ₗ[K] Rect := (Matrix.of e.w).vecMulLinear.compLeft (Fin 3)

def output : Square →ₗ[K] Rect := (Matrix.of e.y).vecMulLinear.compLeft (Fin 3)

theorem input_coeff (Y : Square) (r k : Fin 3) :
    dotProduct (e.input Y r) (e.y k) = Y r k := by
  change dotProduct ((Matrix.of e.w).vecMul (Y r)) (e.y k) = _
  rw [← Matrix.dotProduct_mulVec]
  change (∑ l, Y r l * dotProduct (e.w l) (e.y k)) = _
  simp [e.dual, mul_ite]

theorem input_injective : Function.Injective e.input := by
  intro Y Z h
  funext r k
  rw [← e.input_coeff Y r k, ← e.input_coeff Z r k, h]

theorem range_input : LinearMap.range e.input = colCut v := by
  have hle : LinearMap.range e.input ≤ colCut v := by
    rintro _ ⟨Y, rfl⟩
    apply (mem_widthPlane v v _).mpr
    intro r
    have h : dotProduct (e.input Y r) v = 0 := by
      change dotProduct ((Matrix.of e.w).vecMul (Y r)) v = 0
      rw [← Matrix.dotProduct_mulVec]
      change (∑ k, Y r k * dotProduct (e.w k) v) = 0
      simp [e.orthogonal]
    exact ⟨h, h⟩
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [LinearMap.finrank_range_of_inj e.input_injective, square_finrank]
  exact (dim_colCut e.ne_zero).symm

theorem pair_rows (Y Z : Square) (r s : Fin 3) :
    dotProduct (e.input Y r) (e.output Z s) = dotProduct (Y r) (Z s) := by
  change dotProduct (e.input Y r) ((Matrix.of e.y).vecMul (Z s)) = _
  rw [Matrix.vecMul_eq_sum, dotProduct_sum]
  change (∑ k, dotProduct (e.input Y r) (Z s k • e.y k)) = _
  simp only [dotProduct_smul, e.input_coeff, smul_eq_mul]
  exact dotProduct_comm (Z s) (Y r)

theorem tensor_eq (X Y Z : Square) : tensor X (e.input Y) (e.output Z) = cubeTensor X Y Z := by
  simp only [tensor, cubeTensor, mul_assoc, ← Finset.mul_sum]
  change (∑ i, ∑ j, X i j * dotProduct (e.input Y j) (e.output Z i)) =
    ∑ i, ∑ j, X i j * dotProduct (Y j) (Z i)
  simp only [e.pair_rows]

def pullback (V : Submodule K Rect) : Submodule K Square := V.comap e.input

theorem finrank_pullback {V : Submodule K Rect} (hV : V ≤ colCut v) :
    Module.finrank K (e.pullback V) = dim V := by
  have hr : V ≤ LinearMap.range e.input := by rw [e.range_input]; exact hV
  unfold pullback dim
  rw [(Submodule.equivMapOfInjective e.input e.input_injective (V.comap e.input)).finrank_eq,
    Submodule.map_comap_eq_self hr]

theorem minor {A : Labels} {B C : Code} {J : Slots} {V : Submodule K Rect}
    (hm : Minor A B C J ⊤ V) :
    CubeMinor A (B.comp e.input) (C.comp e.output) J (e.pullback V) := by
  intro X Y hY Z
  exact (hm X (by simp) (e.input Y) hY (e.output Z)).trans (e.tensor_eq X Y Z)

end CubeChart

/-- Transfer any restriction in the width cut to a square restriction of
the same dimension, preserving the square labels and the index set. -/
theorem cube_restriction {A : Labels} {B C : Code} {J : Slots} {v : Wide} (hv : v ≠ 0)
    {V : Submodule K Rect} (hV : V ≤ colCut v) (hm : Minor A B C J ⊤ V) :
    ∃ (W : Submodule K Square) (B' C' : Square →ₗ[K] Word),
      Module.finrank K W = dim V ∧ CubeMinor A B' C' J W := by
  obtain ⟨e⟩ := CubeChart.nonempty hv
  exact ⟨e.pullback V, B.comp e.input, C.comp e.output, e.finrank_pullback hV, e.minor hm⟩

private def unit (i j : Fin 3) : Square := fun r k => if k = j then if r = i then 1 else 0 else 0

private theorem pair_unit (a : Square) (i j : Fin 3) : squarePair a (unit i j) = a i j := by
  simp [squarePair, unit, mul_ite]

private theorem tensor_units (i j j' k k' i' : Fin 3) :
    cubeTensor (unit i j) (unit j' k) (unit i' k') =
      if j = j' ∧ k = k' ∧ i = i' then 1 else 0 := by
  simp only [cubeTensor, mul_assoc, ← Finset.mul_sum]
  simp [unit, mul_ite, ite_and, eq_comm]
  simp only [← ite_and, and_left_comm]

/-- Evaluate on three matrix units and enumerate the surviving slots.
The last unit is transposed to match the trace convention in `Cube23`. -/
theorem cube_minor_full (h : Cube23) {A : Labels} {B C : Square →ₗ[K] Word} {J : Slots}
    (hm : CubeMinor A B C J ⊤) : 23 ≤ J.card := by
  let e : Fin J.card ≃ J := (J.orderIsoOfFin rfl).toEquiv
  apply h J.card (fun s => A (e s)) (fun s j k => B (unit j k) (e s))
    (fun s k i => C (unit i k) (e s))
  intro i j j' k k' i'
  let f (s : Fin 27) := A s i j * B (unit j' k) s * C (unit i' k') s
  change (∑ s, f (e s)) = _
  rw [e.sum_comp (fun s : J => f s), Finset.sum_coe_sort J f]
  simpa only [pair_unit, tensor_units] using hm (unit i j) (unit j' k) (by simp) (unit i' k')

/-- The first conjunct of `CubeBounds` follows from the cubic rank bound. -/
theorem cube_full (h : Cube23) {A : Labels} {B C : Code} {J : Slots} {v : Wide}
    (hv : v ≠ 0) {V : Submodule K Rect} (hV : V ≤ colCut v) (hm : Minor A B C J ⊤ V)
    (hd : 9 ≤ dim V) : 23 ≤ J.card := by
  obtain ⟨W, B', C', hW, hminor⟩ := cube_restriction hv hV hm
  have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm W.finrank_le (by rw [square_finrank, hW]; exact hd))
  rw [htop] at hminor
  exact cube_minor_full h hminor

end Lower28
