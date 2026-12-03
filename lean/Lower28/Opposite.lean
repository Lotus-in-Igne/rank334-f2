module
public import Lower28.Basic

@[expose] public section

open scoped BigOperators

namespace Lower28

abbrev TwoRect := Fin 3 → Fin 2 → K

/-- Pair every row with the two specified width vectors. -/
def pairRows (d : Fin 2 → Wide) : Rect →ₗ[K] TwoRect :=
  (Matrix.of d).mulVecLin.compLeft (Fin 3)

/-- The rectangles whose rows are orthogonal to both width vectors. -/
def widthPlane (v w : Wide) : Submodule K Rect :=
  LinearMap.ker (pairRows ![v, w])

theorem mem_widthPlane (v w : Wide) (Y : Rect) :
    Y ∈ widthPlane v w ↔ ∀ r, dotProduct (Y r) v = 0 ∧ dotProduct (Y r) w = 0 := by
  change (pairRows ![v, w] Y = 0) ↔ _
  constructor
  · intro h r
    rw [dotProduct_comm (Y r) v, dotProduct_comm (Y r) w]
    exact ⟨congrFun (congrFun h r) 0, congrFun (congrFun h r) 1⟩
  · intro h
    funext r j
    fin_cases j
    · exact (dotProduct_comm v (Y r)).trans (h r).1
    · exact (dotProduct_comm w (Y r)).trans (h r).2

/-- At most seven coordinates of B vanish on the entire width plane. -/
def widthPlaneCap (B : Code) : Prop :=
  ∀ (v w : Wide), LinearIndependent K ![v, w] →
    ∀ I : Slots, widthPlane v w ≤ onSlots B Iᶜ → I.card ≤ 7

private theorem pairWidth_surjective {d : Fin 2 → Wide} (hd : LinearIndependent K d) :
    Function.Surjective (Matrix.of d).mulVecLin := by
  let M := Matrix.of d
  apply LinearMap.range_eq_top.mp
  by_contra hn
  obtain ⟨f, hf, hker⟩ := (LinearMap.range M.mulVecLin).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.mpr hn)
  let a : Fin 2 → K := fun i => f (fun j => if i = j then 1 else 0)
  have heval (x : Fin 2 → K) : f x = dotProduct a x := by
    rw [dotProduct_comm]
    exact LinearMap.pi_apply_eq_sum_univ f x
  have hrel : M.vecMul a = 0 := by
    apply dotProduct_eq_zero
    intro y
    rw [← Matrix.dotProduct_mulVec, ← heval]
    exact hker ⟨y, rfl⟩
  have hinj : Function.Injective M.vecMul := Matrix.vecMul_injective_iff.mpr hd
  have ha : a = 0 := hinj (by simpa using hrel)
  apply hf
  apply LinearMap.ext
  intro x
  simp [heval, ha]

private theorem pairRows_surjective {d : Fin 2 → Wide} (hd : LinearIndependent K d) :
    Function.Surjective (pairRows d) := by
  intro X
  choose y hy using fun r => pairWidth_surjective hd (X r)
  exact ⟨y, funext hy⟩

private theorem finrank_rectWidth (n : ℕ) :
    Module.finrank K (Fin 3 → Fin n → K) = 3 * n := by
  rw [Module.finrank_pi_fintype]
  simp

theorem dim_widthPlane {v w : Wide} (h : LinearIndependent K ![v, w]) :
    dim (widthPlane v w) = 6 := by
  have hr := (pairRows ![v, w]).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (pairRows_surjective h), finrank_top] at hr
  change Module.finrank K TwoRect + dim (widthPlane v w) = Module.finrank K Rect at hr
  rw [finrank_rectWidth 2, finrank_rectWidth 4] at hr
  omega

theorem independent_rows_of_nonpure {Z : Rect} (hZ : ∀ u : Vec, Z ∉ pure u) :
    ∃ r s : Fin 3, LinearIndependent K ![Z r, Z s] := by
  have hs : ∃ s, Z s ≠ 0 := by
    by_contra! h
    exact hZ 0 (show Z ∈ pure 0 from ⟨0, by rw [map_zero]; exact (funext h).symm⟩)
  obtain ⟨s, hs⟩ := hs
  by_contra! hn
  have hmult (r : Fin 3) : ∃ a : K, a • Z s = Z r := by
    by_contra! h
    exact hn r s (linearIndependent_fin2.mpr ⟨hs, h⟩)
  choose u hu using hmult
  exact hZ u ⟨Z s, funext hu⟩

private theorem evalRow_single_one (r : Fin 3) (Y : Rect) :
    evalRow (Pi.single r 1) Y = Y r := by
  funext j
  exact single_one_dotProduct r (fun t => Y t j)

private theorem identities_entry {A : Labels} {B C : Code} (h : Identities A B C)
    (Y Z : Rect) (r s : Fin 3) :
    (∑ i, A i s r * B Y i * C Z i) = dotProduct (Y r) (Z s) := by
  have ha (i : Fin 27) : response (project A (Pi.single s 1)) (Pi.single r 1) i = A i s r := by
    rw [response, dotProduct_single_one]
    exact single_one_dotProduct s (fun t => A i t r)
  simpa only [ha, evalRow_single_one] using h (Pi.single s 1) (Pi.single r 1) Y Z

/-- Disjoint supports kill every row pairing in the contraction. -/
theorem opposite_rows_orthogonal {A : Labels} {B C : Code} (h : Identities A B C)
    {Y Z : Rect} (hY : Y ∈ onSlots B (hits (C Z))ᶜ) (r s : Fin 3) :
    dotProduct (Y r) (Z s) = 0 := by
  rw [← identities_entry h Y Z r s]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : C Z i = 0
  · simp [hi]
  · have hb : B Y i = 0 := hY i (by simp [hits, hi])
    simp [hb]

/-- The opposite subspace lies in a six-dimensional width plane. Equality
would force B to vanish on that plane at all eight indices hit by C Z. -/
theorem largeOpposite_of_widthPlaneCap {A : Labels} {B C : Code}
    (h : Identities A B C) (hcap : widthPlaneCap B) : largeOpposite B C := by
  intro Z hZ hw
  obtain ⟨r, s, hrs⟩ := independent_rows_of_nonpure hZ
  have hle : onSlots B (hits (C Z))ᶜ ≤ widthPlane (Z r) (Z s) := by
    intro Y hY
    exact (mem_widthPlane _ _ _).mpr fun t =>
      ⟨opposite_rows_orthogonal h hY t r, opposite_rows_orthogonal h hY t s⟩
  have hd := dim_widthPlane hrs
  by_contra! hlarge
  have heq : onSlots B (hits (C Z))ᶜ = widthPlane (Z r) (Z s) := by
    apply Submodule.eq_of_le_of_finrank_le hle
    change dim (widthPlane (Z r) (Z s)) ≤ dim (onSlots B (hits (C Z))ᶜ)
    omega
  have hsmall := hcap _ _ hrs (hits (C Z)) heq.ge
  change (hits (C Z)).card = 8 at hw
  omega

/-- Rank bound for the product of a 3 × 3 matrix with a 3 × 2 matrix.
Checking the square input on matrix units suffices by trilinearity. The
index set is a subset of the original slots to avoid renumbering terms. -/
def widthTwoRank15 : Prop :=
  ∀ (I : Slots) (A : Labels) (B C : TwoRect →ₗ[K] Word),
    (∀ (r s : Fin 3) (Y Z : TwoRect),
      (∑ i ∈ I, A i s r * B Y i * C Z i) = dotProduct (Y r) (Z s)) →
    15 ≤ I.card

/-- Use a basis of the common orthogonal complement for the input and its
transpose for the output. The transpose is surjective even for an isotropic plane. -/
theorem widthPlane_restriction {v w : Wide} (h : LinearIndependent K ![v, w]) :
    ∃ (E : TwoRect →ₗ[K] Rect) (F : Rect →ₗ[K] TwoRect),
      (∀ Y, E Y ∈ widthPlane v w) ∧ Function.Surjective F ∧
      ∀ Y Z r s, dotProduct (E Y r) (Z s) = dotProduct (Y r) (F Z s) := by
  let M := Matrix.of ![v, w]
  let W := LinearMap.ker M.mulVecLin
  have hW : Module.finrank K W = 2 := by
    have hr := M.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (pairWidth_surjective h), finrank_top] at hr
    change Module.finrank K (Fin 2 → K) + Module.finrank K W =
      Module.finrank K (Fin 4 → K) at hr
    simp only [Module.finrank_pi, Fintype.card_fin] at hr
    omega
  let b := Module.finBasisOfFinrankEq K W hW
  let d : Fin 2 → Wide := fun j => (b j).val
  have hd : LinearIndependent K d := b.linearIndependent.map' W.subtype W.ker_subtype
  refine ⟨(Matrix.of d).vecMulLinear.compLeft (Fin 3), pairRows d, ?_,
    pairRows_surjective hd, ?_⟩
  · intro Y
    change pairRows ![v, w] _ = 0
    funext r
    change (Matrix.of d).vecMul (Y r) ∈ W
    rw [Matrix.vecMul_eq_sum]
    exact W.sum_mem fun j _ => W.smul_mem _ (b j).property
  · intro Y Z r s
    exact (Matrix.dotProduct_mulVec (Y r) (Matrix.of d) (Z s)).symm

end Lower28
