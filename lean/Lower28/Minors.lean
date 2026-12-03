module
public import Lower28.Model
public import Lower28.Weak
public import Lower28.Light

@[expose] public section

open scoped BigOperators
namespace Lower28

/-- Trilinear form in ordinary output order. -/
def tensor (X : Square) (Y Z : Rect) : K :=
  ∑ j, ∑ t, ∑ k, X j t * Y t k * Z j k

def Minor (A : Labels) (B C : Code) (J : Slots)
    (U : Submodule K Square) (V : Submodule K Rect) : Prop :=
  ∀ X ∈ U, ∀ Y ∈ V, ∀ Z : Rect,
    ∑ i ∈ J, squarePair (A i) X * B Y i * C Z i = tensor X Y Z

def rowCut (u : Vec) : Submodule K Square where
  carrier := {X | ∀ t, ∑ j, u j * X j t = 0}
  zero_mem' := by simp
  add_mem' := by intro X Y h g t; simp [mul_add, Finset.sum_add_distrib, h t, g t]
  smul_mem' := by intro a X h t; simp [mul_left_comm, ← Finset.mul_sum, h t]

def colCut (v : Wide) : Submodule K Rect := widthPlane v v

def colSpace (v : Wide) : Submodule K Rect :=
  LinearMap.range (show Vec →ₗ[K] Rect from {
    toFun := fun u => lineMap u v
    map_add' := by intro u w; ext i j; simp [lineMap, add_mul]
    map_smul' := by intro a u; ext i j; simp [lineMap, mul_assoc] })

def aCut (A : Labels) (I : Slots) : Submodule K Square where
  carrier := {X | ∀ i ∈ I, squarePair (A i) X = 0}
  zero_mem' := by simp [squarePair]
  add_mem' := by
    intro X Y h g i hi
    have h1 := h i hi
    have h2 := g i hi
    simp only [squarePair] at h1 h2
    simp [squarePair, mul_add, Finset.sum_add_distrib, h1, h2]
  smul_mem' := by
    intro a X h i hi
    have h1 := h i hi
    simp only [squarePair] at h1
    simp [squarePair, mul_left_comm, ← Finset.mul_sum, h1]

def lineOne (B : Code) : Prop :=
  ∀ v ≠ 0, ∀ I : Slots, colCut v ≤ onSlots B Iᶜ → I.card ≤ 1

def rowTwo (A : Labels) : Prop :=
  ∀ u ≠ 0, ∀ I : Slots, rowCut u ≤ aCut A I → I.card ≤ 2

/-- Lower bounds for a cubic product and its one- and two-dimensional quotients.
The last bound concerns formulas with at most two pure square labels per column direction. -/
def CubeBounds : Prop :=
  ∀ (A : Labels) (B C : Code) (J : Slots) (v : Wide), v ≠ 0 →
    ∀ V : Submodule K Rect, V ≤ colCut v → Minor A B C J ⊤ V →
    (9 ≤ dim V → 23 ≤ J.card) ∧ (8 ≤ dim V → 21 ≤ J.card) ∧
    (7 ≤ dim V → rowTwo (flip A) → 19 ≤ J.card)

/-- Lower bounds for a two-row product and its point restrictions,
when the right slot has no repeated pure width. -/
def RowBounds : Prop :=
  ∀ (A : Labels) (B C : Code) (J : Slots) (u : Vec), u ≠ 0 →
    ∀ U : Submodule K Square, U ≤ rowCut u → lineOne B → Minor A B C J U ⊤ →
    (6 ≤ Module.finrank K U → 21 ≤ J.card) ∧ (5 ≤ Module.finrank K U → 19 ≤ J.card)

/-- At optimal length the two-column product span contains exactly the listed
nonzero decomposable elements. -/
def PairBounds : Prop :=
  ∀ (A : Labels) (B C : Code) (J : Slots) (v w : Wide), LinearIndependent K ![v, w] →
    ∀ V : Submodule K Rect, V = widthPlane v w → Minor A B C J ⊤ V →
    15 ≤ J.card ∧ (J.card = 15 → ∀ (a : Square) (b : V →ₗ[K] K) (c : Word),
      (∀ (X : Square) (Y : V), squarePair a X * b Y =
        ∑ i ∈ J, c i * squarePair (A i) X * B Y i) →
      a = 0 ∨ b = 0 ∨ ∃ i ∈ J, a = A i ∧ ∀ Y : V, b Y = B Y i)

theorem minor_of_identities {A : Labels} {B C : Code} (ht : Identities A B C) :
    Minor A B C Finset.univ ⊤ ⊤ := by
  intro X _ Y _ Z
  have he (j t : Fin 3) :
      (∑ i, A i j t * B Y i * C Z i) = ∑ k, Y t k * Z j k := by
    have h := ht (Pi.single j 1) (Pi.single t 1) Y Z
    simpa [response, project, evalRow, dotProduct, Pi.single_apply, ite_mul, mul_ite] using h
  unfold squarePair tensor
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp_rw [mul_comm (A _ j t) (X j t), mul_assoc, ← Finset.mul_sum]
  simpa only [mul_assoc] using congrArg (X j t * ·) (he j t)

theorem dim_colSpace {v : Wide} (hv : v ≠ 0) : dim (colSpace v) = 3 := by
  unfold dim colSpace
  rw [LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
  intro x y h
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  funext t
  exact mul_right_cancel₀ hk (congrFun (congrFun h t) k)

private def colTest (v : Wide) : Rect →ₗ[K] Vec where
  toFun Y t := dotProduct (Y t) v
  map_add' Y Z := by ext; simp
  map_smul' a Y := by ext; simp

private def rowTest (u : Vec) : Square →ₗ[K] Vec where
  toFun X t := ∑ j, u j * X j t
  map_add' X Y := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a X := by ext; simp [mul_left_comm, Finset.mul_sum]

theorem dim_colCut {v : Wide} (hv : v ≠ 0) : dim (colCut v) = 9 := by
  have he : colCut v = LinearMap.ker (colTest v) := by
    ext Y
    simp [colCut, mem_widthPlane, colTest, funext_iff]
  have h : Function.Surjective (colTest v) := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    intro x
    refine ⟨fun t => Pi.single k (x t / v k), ?_⟩
    funext t
    simp [colTest, div_mul_cancel₀, show v k ≠ 0 from hk]
  have hh := (colTest v).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h, finrank_top, ← he] at hh
  have hr : Module.finrank K Rect = 12 := by
    rw [Module.finrank_pi_fintype]
    simp [Wide]
  rw [hr, show Module.finrank K Vec = 3 from Module.finrank_fin_fun K] at hh
  unfold dim
  omega

theorem dim_rowCut {u : Vec} (hu : u ≠ 0) : Module.finrank K (rowCut u) = 6 := by
  have he : rowCut u = LinearMap.ker (rowTest u) := by
    ext X
    simp [rowCut, rowTest, funext_iff]
  have h : Function.Surjective (rowTest u) := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
    intro x
    refine ⟨fun i t => if i = j then x t / u j else 0, ?_⟩
    funext t
    simp [rowTest, mul_ite, mul_div_cancel₀, show u j ≠ 0 from hj]
  have hh := (rowTest u).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h, finrank_top, ← he] at hh
  have hr : Module.finrank K Square = 9 := by
    rw [Module.finrank_pi_fintype]
    simp [Vec]
  rw [hr, show Module.finrank K Vec = 3 from Module.finrank_fin_fun K] at hh
  omega

theorem tensor_colCut {v : Wide} {Y Z : Rect} (hY : Y ∈ colCut v)
    (hZ : Z ∈ colSpace v) (X : Square) : tensor X Y Z = 0 := by
  obtain ⟨u, rfl⟩ := hZ
  change (∑ j, ∑ t, ∑ k, X j t * Y t k * (u j * v k)) = 0
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro t _
  have hz := ((mem_widthPlane v v Y).mp hY t).1
  simp_rw [mul_mul_mul_comm (X j t) (Y t _) (u j), ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ hz

theorem tensor_rowCut {u : Vec} {X : Square} {Z : Rect} (hX : X ∈ rowCut u)
    (hZ : Z ∈ pure u) (Y : Rect) : tensor X Y Z = 0 := by
  obtain ⟨v, rfl⟩ := hZ
  change (∑ j, ∑ t, ∑ k, X j t * Y t k * (u j * v k)) = 0
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  simp_rw [mul_mul_mul_comm (X _ t) (Y t k), mul_comm (X _ t) (u _),
    ← Finset.sum_mul, hX t, zero_mul]

end Lower28
