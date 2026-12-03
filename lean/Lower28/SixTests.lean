module
public import Lower28.SixSpaceData

@[expose] public section
namespace Lower28.SixSpaces

abbrev Left := Fin 2 → Vec
abbrev Product := Left → Rect → K

def bit (b k : ℕ) : K := if b.testBit k then 1 else 0
def inputA (b : ℕ) : Left := fun i k => bit b (3 * i.val + k.val)
def inputB (b : ℕ) : Rect := fun i k => bit b (4 * i.val + k.val)
def width (b : ℕ) : Wide := fun k => bit b k.val

def pairA (a : ℕ) (X : Left) : K := ∑ r, dotProduct (inputA a r) (X r)
def pairB (b : ℕ) : Rect →ₗ[K] K where
  toFun Y := ∑ r, dotProduct (inputB b r) (Y r)
  map_add' Y Z := by simp [Finset.sum_add_distrib]
  map_smul' c Y := by simp [Finset.mul_sum]

def generator (c : Fin 6) (j : Fin 20) : Product :=
  fun X Y => pairA (generators c j).1 X * pairB (generators c j).2 Y

def space (c : Fin 6) := Submodule.span K (Set.range (generator c))

def chart (d : Fin 13) : Fin 6 := if h : d.val < 12 then ⟨d.val / 2, by omega⟩ else 4
def X (d : Fin 13) (l : Fin 12) := inputA (tests d l).1
def Y (d : Fin 13) (l : Fin 12) := inputB (tests d l).2

def alt (d : Fin 13) (z : K) : ℕ := if z = 0 then right₀ d else right₁ d

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem matches_generators : ∀ (d : Fin 13) (l : Fin 12), d ≠ 12 ∨ l ≠ 11 →
    ∀ j, generator (chart d) j (X d l) (Y d l) = bit (signatures d) j.val := by
  decide +kernel

theorem matches_right : ∀ (d : Fin 13) (z : K) (l : Fin 12),
    pairB (alt d z) (Y d l) = if d = 12 ∧ l = 11 then z else 1 := by
  decide +kernel

def units (r : Fin 3) (k : Fin 4) : Rect := Pi.single r (Pi.single k 1)

theorem recover_units : ∀ (d : Fin 13) (r : Fin 3) (k : Fin 4),
    (∑ l : Fin 12, bit (coordinates d ⟨4 * r.val + k.val, by omega⟩) l.val • Y d l) =
      units r k := by
  decide +kernel

/-- All twelve right tests together determine a linear form on the right input. -/
theorem ext_tests {d : Fin 13} {f g : Rect →ₗ[K] K} (he : ∀ l, f (Y d l) = g (Y d l)) :
    f = g := by
  have unit_eq (r : Fin 3) (k : Fin 4) : f (units r k) = g (units r k) := by
    rw [← recover_units d r k]
    simp only [map_sum, map_smul, he]
  apply LinearMap.ext
  intro V
  have hv : V = ∑ r, ∑ k, V r k • units r k := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [units, Fin.sum_univ_three, Fin.sum_univ_four, Pi.single_apply]
  rw [hv]
  simp only [map_sum, map_smul, unit_eq]

/-- Every simple product in this space detected by a probe has a prescribed right factor.
The last test family allows two possibilities. -/
theorem detected {d : Fin 13} {a : Left → K} {b : Rect →ₗ[K] K}
    (hs : (fun x y => a x * b y) ∈ space (chart d))
    (h : a (X d 0) * b (Y d 0) ≠ 0) :
    b = pairB (alt d (b (Y d 11))) := by
  apply ext_tests (d := d)
  intro l
  rw [matches_right]
  split
  · next hh => rw [hh.2]
  · next hh =>
    have hx : d ≠ 12 ∨ l ≠ 11 := by tauto
    have he : ∀ p ∈ space (chart d), p (X d l) (Y d l) = p (X d 0) (Y d 0) := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨j, rfl⟩ := hp
        rw [matches_generators d l hx, matches_generators d 0 (Or.inr (by decide))]
      | zero => rfl
      | add p q _ _ hp hq => exact congrArg₂ (· + ·) hp hq
      | smul c p _ hp => exact congrArg (c • ·) hp
    have hz : a (X d l) * b (Y d l) ≠ 0 := (he _ hs).symm ▸ h
    exact (show ∀ v : K, v ≠ 0 → v = 1 by decide) _ (right_ne_zero_of_mul hz)

end Lower28.SixSpaces
