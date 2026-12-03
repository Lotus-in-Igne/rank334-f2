module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
namespace Lower28

abbrev K := ZMod 2
abbrev Vec := Fin 3 → K
abbrev Wide := Fin 4 → K
abbrev Rect := Fin 3 → Wide
abbrev Word := Fin 27 → K
abbrev Code := Rect →ₗ[K] Word
abbrev Slots := Finset (Fin 27)
abbrev Row := Fin 27 → Vec
abbrev Square := Fin 3 → Vec
abbrev Labels := Fin 27 → Square

def project (A : Labels) (p : Vec) : Row := fun i k => ∑ j, p j * A i j k
def flip (A : Labels) : Labels := fun i j k => A i k j

def hits (w : Word) : Slots := Finset.univ.filter (fun i => w i ≠ 0)
def wt (w : Word) : ℕ := (hits w).card

def response (α : Row) (x : Vec) : Word := fun i => dotProduct (α i) x
def fibre (α : Row) (v : Vec) : Slots := Finset.univ.filter (fun i => α i = 0 ∨ α i = v)

def evalRow (x : Vec) : Rect →ₗ[K] Wide where
  toFun Y j := ∑ t, x t * Y t j
  map_add' Y Z := by ext j; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a Y := by ext j; simp [Finset.mul_sum, mul_left_comm]

def lineMap (u : Vec) : Wide →ₗ[K] Rect where
  toFun v i j := u i * v j
  map_add' v w := by ext i j; simp [mul_add]
  map_smul' a v := by ext i j; simp [mul_left_comm]

def pure (u : Vec) : Submodule K Rect := LinearMap.range (lineMap u)
def plane (p : Vec) : Submodule K Rect := LinearMap.ker (evalRow p)

def onSlots (L : Code) (I : Slots) : Submodule K Rect where
  carrier := {Y | ∀ i, i ∉ I → L Y i = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i hi; simp [hx i hi, hy i hi]
  smul_mem' := by intro a x hx i hi; simp [hx i hi]

noncomputable def dim (U : Submodule K Rect) := Module.finrank K U

def distance8 (L : Code) : Prop := ∀ Y ≠ 0, 8 ≤ wt (L Y)

def cap (n : ℕ) : ℕ :=
  if n < 8 then 0 else if n < 12 then 1 else if n < 14 then 2
  else if n < 15 then 3 else if n < 16 then 4 else if n < 18 then 5 else n - 12

def RowIdentity (p : Vec) (α : Row) (B C : Code) : Prop :=
  ∀ (x : Vec) (Y Z : Rect),
    (∑ i, response α x i * B Y i * C Z i) = dotProduct (evalRow x Y) (evalRow p Z)

def Identities (A : Labels) (B C : Code) : Prop :=
  ∀ p, RowIdentity p (project A p) B C

def fullLine (L : Code) : Prop :=
  ∀ (u : Vec), u ≠ 0 → ∀ I : Slots, pure u ≤ onSlots L I → 17 ≤ I.card

def largeOpposite (B C : Code) : Prop :=
  ∀ (Z : Rect), (∀ u : Vec, Z ∉ pure u) → wt (C Z) = 8 →
    dim (onSlots B (hits (C Z))ᶜ) ≤ 5

def localized (A : Labels) (C : Code) : Prop :=
  ∀ (p : Vec), p ≠ 0 → ∀ (Z : Rect), Z ∈ plane p →
    (∀ u : Vec, Z ∉ pure u) → wt (C Z) = 8 →
    ∃ q ≠ 0, Z ∈ onSlots C (fibre (project A p) q)

end Lower28
