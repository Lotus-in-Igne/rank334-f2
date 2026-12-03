module
public import Lower28.RowOrbits
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The marked ID28 hyperplane

On the square corner, the nine translated nilpotent pencils distinguish all
sixteen binary labels. At length fourteen each pencil kills exactly two slots.
Exchanging a pivot with a surviving slot therefore preserves its label.

The split identity at equality supplies two invertible anchors. For each
inner direction the four corresponding output matrices span the joint kernel
of the anchor tests. This determines the possible B widths for the four pure
second-row slots, even after changing bases inside each group.
-/

@[expose] public section

open scoped BigOperators Matrix
open Module

namespace Lower28.MarkedCorner

section Pencil

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] [Fintype ι]

/-- A simultaneous dyadic decomposition of the identity and a square-zero map
uses at least the ambient dimension plus the rank of the square-zero map. -/
theorem squareZero_pencil_lower (N : V →ₗ[k] V) (hN : ∀ x, N (N x) = 0)
    (α β : ι → k) (b : ι → V →ₗ[k] k) (c : ι → V)
    (hI : ∀ x, ∑ i, (α i * b i x) • c i = x)
    (hB : ∀ x, ∑ i, (β i * b i x) • c i = N x) :
    finrank k V + finrank k (LinearMap.range N) ≤ Fintype.card ι := by
  classical
  -- The difference of the two coefficient lists synthesizes to zero.
  let C : (ι → k) →ₗ[k] V := Fintype.linearCombination k c
  have hC (u : ι → k) : C u = ∑ i, u i • c i := rfl
  have hsur : Function.Surjective C := fun x => ⟨_, (hC (fun i => α i * b i x)).trans (hI x)⟩
  let F : V →ₗ[k] (ι → k) := LinearMap.pi fun i => α i • ((b i).comp N) - β i • b i
  have hF (x : V) (i : ι) : F x i = α i * b i (N x) - β i * b i x := rfl
  have hzero : LinearMap.range F ≤ LinearMap.ker C := by
    rintro _ ⟨x, rfl⟩
    change C (F x) = 0
    simp only [hC, hF, sub_smul, Finset.sum_sub_distrib, hI, hB, sub_self]
  let S := LinearMap.ker F
  have coords {x : V} (hx : x ∈ S) (i : ι) : α i * b i (N x) = β i * b i x :=
    sub_eq_zero.mp (congrFun (show F x = 0 from hx) i)
  let R := N.domRestrict S
  let inclusion : LinearMap.ker R →ₗ[k] V := S.subtype.comp (LinearMap.ker R).subtype
  have hinj : Function.Injective inclusion := Subtype.val_injective.comp Subtype.val_injective
  have hsub : LinearMap.range R ⊔ LinearMap.range inclusion ≤ LinearMap.ker N := by
    apply sup_le
    · rintro _ ⟨x, rfl⟩
      exact hN x.val
    · rintro _ ⟨x, rfl⟩
      exact x.property
  -- In ker N, the image of N on S is disjoint from the kernel of its restriction.
  have hdis : Disjoint (LinearMap.range R) (LinearMap.range inclusion) := by
    apply Submodule.disjoint_def.mpr
    rintro y ⟨x, hx⟩ ⟨z, rfl⟩
    have hy : N (inclusion z) = 0 := z.property
    have he (i : ι) : α i * b i (inclusion z) = 0 := by
      by_cases hb : β i = 0
      · rw [← hx]
        change α i * b i (N x.val) = 0
        rw [coords x.property, hb, zero_mul]
      · have hz := coords z.val.property i
        change α i * b i (N (inclusion z)) = β i * b i (inclusion z) at hz
        rw [hy, map_zero, mul_zero] at hz
        rw [(mul_eq_zero.mp hz.symm).resolve_left hb, mul_zero]
    rw [← hI (inclusion z)]
    simp [he]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range R) (LinearMap.range inclusion)
  rw [hdis.eq_bot, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hinj] at hdim
  have hker : finrank k S ≤ finrank k (LinearMap.ker N) := by
    rw [← R.finrank_range_add_finrank_ker, ← hdim]
    exact Submodule.finrank_mono hsub
  have h₁ := Submodule.finrank_mono hzero
  have h₂ := C.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, finrank_pi] at h₂
  have h₃ := F.finrank_range_add_finrank_ker
  have h₄ := N.finrank_range_add_finrank_ker
  change finrank k (LinearMap.ker F) ≤ _ at hker
  omega

end Pencil

abbrev Square2 := Matrix (Fin 2) (Fin 2) K
abbrev Block := Matrix (Fin 2) (Fin 4) K

def pairing (a X : Square2) : K := ∑ j, dotProduct (a j) (X j)

def CornerFormula {ι : Type*} [Fintype ι] (a : ι → Square2)
    (b : ι → Block →ₗ[K] K) (c : ι → Block) : Prop :=
  ∀ X Y, ∑ i, (pairing (a i) X * b i Y) • c i = X * Y

def leftMul (X : Square2) : Block →ₗ[K] Block where
  toFun Y := X * Y
  map_add' := Matrix.mul_add X
  map_smul' t Y := Matrix.mul_smul X t Y

private lemma dim_block : finrank K Block = 8 := by
  change finrank K (Fin 2 → Wide) = 8
  simp [finrank_pi_fintype, Wide]

def upperUnit : Square2 := !![0, 1; 0, 0]

def topRow : Wide →ₗ[K] Block :=
  LinearMap.pi fun j => if j = 0 then LinearMap.id else 0

private lemma E_apply (Y : Block) : leftMul upperUnit Y = topRow (Y 1) := by
  ext j k
  change (upperUnit * Y) j k = ((if j = 0 then LinearMap.id else (0 : Wide →ₗ[K] Wide)) (Y 1)) k
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases j <;> simp [upperUnit]

private lemma nil_square (Y : Block) : leftMul upperUnit (leftMul upperUnit Y) = 0 := by
  rw [E_apply, E_apply]
  change topRow ((0 : Wide →ₗ[K] Wide) (Y 1)) = 0
  simp

private lemma rank_E : finrank K (LinearMap.range (leftMul upperUnit)) = 4 := by
  have hr : LinearMap.range (leftMul upperUnit) = LinearMap.range topRow := by
    apply le_antisymm
    · rintro _ ⟨Y, rfl⟩
      exact ⟨_, (E_apply Y).symm⟩
    · rintro _ ⟨w, rfl⟩
      exact ⟨![0, w], E_apply _⟩
  rw [hr, LinearMap.finrank_range_of_inj, finrank_fin_fun]
  intro x y h
  simpa [topRow] using congrFun h 0

/-- The four-column pencil with slices I and E₁₂. -/
theorem nilpotent_pencil_lower12 {ι : Type*} [Fintype ι]
    (α β : ι → K) (b : ι → Block →ₗ[K] K) (c : ι → Block)
    (hI : ∀ Y, ∑ i, (α i * b i Y) • c i = Y)
    (hE : ∀ Y, ∑ i, (β i * b i Y) • c i = leftMul upperUnit Y) : 12 ≤ Fintype.card ι := by
  simpa only [dim_block, rank_E] using squareZero_pencil_lower _ nil_square α β b c hI hE

/-- Each involution moves one of the three binary line directions to the
coordinate line. Independent left and right choices give nine pencils. -/
private def change2 : Fin 3 → Square2 := ![1, !![0, 1; 1, 0], !![1, 0; 1, 1]]

private lemma change2_sq : ∀ t, change2 t * change2 t = 1 := by decide

abbrev PencilIndex := Fin 3 × Fin 3

private def pId (t : PencilIndex) : Square2 := change2 t.1 * change2 t.2
private def pNil (t : PencilIndex) : Square2 := change2 t.1 * upperUnit * change2 t.2

private def live (a : Square2) (t : PencilIndex) : Prop :=
  pairing a (pId t) ≠ 0 ∨ pairing a (pNil t) ≠ 0

private instance (a : Square2) (t : PencilIndex) : Decidable (live a t) :=
  inferInstanceAs (Decidable (_ ∨ _))

variable {ι : Type*} [Fintype ι] {a : ι → Square2} {b : ι → Block →ₗ[K] K} {c : ι → Block}

private lemma pencil_live (h : CornerFormula a b c) (t : PencilIndex) :
    12 ≤ (Finset.univ.filter (fun i => live (a i) t)).card := by
  classical
  let J := Finset.univ.filter fun i => live (a i) t
  let L := change2 t.1
  let R := change2 t.2
  have sum_slice (X : Square2) (hk : ∀ i ∉ J, pairing (a i) X = 0) (Y : Block) :
      ∑ i : J, (pairing (a i) X * b i (R * Y)) • (L * c i) = L * (X * (R * Y)) := by
    change _ = (leftMul L) (X * (R * Y))
    rw [← h X (R * Y), map_sum]
    simp only [map_smul]
    rw [Finset.sum_coe_sort J (fun i => (pairing (a i) X * b i (R * Y)) • (L * c i))]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp [hk i hi]
  have h₀ (Y : Block) := sum_slice (pId t) (fun i hi => by
    by_contra hn; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hn⟩)) Y
  have h₁ (Y : Block) := sum_slice (pNil t) (fun i hi => by
    by_contra hn; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hn⟩)) Y
  have hcancel (A : Square2) (Z : Block) (hs : A * A = 1) : A * (A * Z) = Z := by
    rw [← Matrix.mul_assoc, hs, Matrix.one_mul]
  have hlen := nilpotent_pencil_lower12 (ι := J)
    (fun i => pairing (a i) (pId t)) (fun i => pairing (a i) (pNil t))
    (fun i => (b i).comp (leftMul R)) (fun i => L * c i)
    (fun Y => by
      refine (h₀ Y).trans ?_
      simp only [pId, Matrix.mul_assoc, L, R, hcancel _ _ (change2_sq _)])
    (fun Y => by
      change _ = upperUnit * Y
      refine (h₁ Y).trans ?_
      simp only [pNil, Matrix.mul_assoc, L, R, hcancel _ _ (change2_sq _)])
  simpa only [Fintype.card_coe] using hlen

/-- A full-rank binary label has two independent rows. -/
def full (f : Square2) : Prop := f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ f 0 ≠ f 1

instance (f : Square2) : Decidable (full f) := inferInstanceAs (Decidable (_ ∧ _))

private lemma incidence : ∀ f : Square2,
    (∑ t : PencilIndex, if live f t then 1 else 0) + (if full f then 2 else 0) ≤ (8 : ℕ) := by
  decide

/-- Double counting the terms which survive the nine nilpotent pencils. -/
theorem corner_incidence (h : CornerFormula a b c) :
    108 + 2 * (Finset.univ.filter (fun i => full (a i))).card ≤ 8 * Fintype.card ι := by
  classical
  have hp (t : PencilIndex) : 12 ≤ ∑ i, if live (a i) t then 1 else 0 := by
    simpa only [Finset.card_filter] using pencil_live h t
  have hlo := Finset.sum_le_sum (fun (t : PencilIndex) (_ : t ∈ Finset.univ) => hp t)
  have hhi := Finset.sum_le_sum (fun (i : ι) (_ : i ∈ Finset.univ) => incidence (a i))
  rw [Finset.sum_comm] at hlo
  rw [Finset.sum_add_distrib] at hhi
  have e : (∑ i, if full (a i) then (2 : ℕ) else 0) =
      2 * (Finset.univ.filter (fun i => full (a i))).card := by
    rw [Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> decide
  rw [e] at hhi
  simp at hlo hhi
  omega

private lemma unit_slice (h : CornerFormula a b c) (j t : Fin 2) (Y : Block) (r : Fin 2) (k : Fin 4) :
    ∑ i, (a i j t * b i Y) * c i r k = if r = j then Y t k else 0 := by
  have he := congrArg (fun Z : Block => Z r k) (h (Matrix.single j t 1) Y)
  fin_cases j <;> fin_cases t <;> fin_cases r <;>
    simpa [pairing, dotProduct, Matrix.single, Matrix.mul_apply, Matrix.sum_apply] using he

abbrev Two := Fin 2 → K

def innerRow (v : Two) (w : Wide) : Block := fun t k => v t * w k

private def rowAction (f : Square2) : Two →ₗ[K] Two := f.vecMulLinear

private lemma rowAction_apply (f : Square2) (u : Two) (t : Fin 2) :
    rowAction f u t = ∑ r, f r t * u r := by simp [rowAction, Matrix.vecMul, dotProduct, mul_comm]

private lemma full_iff_onto : ∀ f : Square2, full f ↔ Function.Surjective (rowAction f) := by decide
private lemma full_iff_inj : ∀ f : Square2, full f ↔ Function.Injective (rowAction f) := by decide

private abbrev Split (a : ι → Square2) := (i : ι) → LinearMap.range (rowAction (a i))
private abbrev Blocks := Fin 2 → Block

private def encode (a : ι → Square2) (b : ι → Block →ₗ[K] K) : Blocks →ₗ[K] Split a :=
  LinearMap.pi fun i => (rowAction (a i)).rangeRestrict.comp
    (LinearMap.pi fun r => (b i).comp (LinearMap.proj r))

private def decode (a : ι → Square2) (c : ι → Block) : Split a →ₗ[K] Blocks where
  toFun z r t k := ∑ i, (z i).val t * c i r k
  map_add' z z' := by
    ext r t k
    change ∑ i, ((z i).val t + (z' i).val t) * c i r k =
      (∑ i, (z i).val t * c i r k) + ∑ i, (z' i).val t * c i r k
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' u z := by
    ext r t k
    change ∑ i, (u * (z i).val t) * c i r k = u * ∑ i, (z i).val t * c i r k
    simp [Finset.mul_sum, mul_assoc]

private lemma reconstruct (h : CornerFormula a b c) (Z : Blocks) : decode a c (encode a b Z) = Z := by
  funext r t k
  change ∑ i, rowAction (a i) (fun j => b i (Z j)) t * c i r k = _
  simp_rw [rowAction_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [unit_slice h]
  simp

private lemma split_dim (a : ι → Square2) :
    finrank K (Split a) ≤ Fintype.card ι + (Finset.univ.filter fun i => full (a i)).card := by
  have bound (f : Square2) : finrank K (LinearMap.range (rowAction f)) ≤ 1 + if full f then 1 else 0 := by
    by_cases hf : full f
    · simpa [hf, Two] using (LinearMap.range (rowAction f)).finrank_le
    · have ht : LinearMap.range (rowAction f) ≠ ⊤ :=
        fun he => hf ((full_iff_onto f).mpr (LinearMap.range_eq_top.mp he))
      have hh := Submodule.finrank_lt ht
      rw [finrank_fin_fun] at hh
      simp [hf]; omega
  rw [finrank_pi_fintype]
  exact (Finset.sum_le_sum (fun i _ => bound (a i))).trans_eq (by simp [Finset.sum_add_distrib])

private lemma blocks_dim : finrank K Blocks = 16 := by simp [finrank_pi_fintype, dim_block]

/-- Flattening the corner gives a split surjection onto sixteen coordinates. -/
theorem corner_flattening (h : CornerFormula a b c) :
    16 ≤ Fintype.card ι + (Finset.univ.filter (fun i => full (a i))).card := by
  have hsur : Function.Surjective (decode a c) := fun Z => ⟨_, reconstruct h Z⟩
  exact blocks_dim ▸ (LinearMap.finrank_le_finrank_of_surjective hsur).trans (split_dim a)

/-- Every four-column square corner takes at least fourteen products. At
fourteen exactly two first-slot labels are invertible. -/
theorem corner_lower14 (h : CornerFormula a b c) :
    14 ≤ Fintype.card ι ∧ (Fintype.card ι = 14 →
      (Finset.univ.filter (fun i => full (a i))).card = 2) := by
  have := corner_incidence h
  have := corner_flattening h
  omega

/-- At length fourteen the split factors are dual. Test one term on any
vector in its row space and read the result at any other term. -/
private theorem corner_dual [DecidableEq ι] (h : CornerFormula a b c) (hn : Fintype.card ι = 14)
    (i j : ι) (v : Two) (hv : v ∈ LinearMap.range (rowAction (a i))) :
    rowAction (a j) (fun r => b j (innerRow v (c i r))) = if j = i then v else 0 := by
  classical
  have hs : Function.Surjective (decode a c) := fun Z => ⟨_, reconstruct h Z⟩
  have hle := split_dim a
  rw [(corner_lower14 h).2 hn, hn] at hle
  have hinj : Function.Injective (decode a c) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (by simpa [blocks_dim] using hle) (LinearMap.finrank_le_finrank_of_surjective hs))).mpr hs
  let z : Split a := Pi.single i ⟨v,hv⟩
  have spec (l : ι) : (z l).val = if l = i then v else 0 := by
    by_cases e : l = i
    · subst l; simp [z]
    · simp [z, e]
  have hd : decode a c z = fun r => innerRow v (c i r) := by
    funext r t k
    change ∑ l, (z l).val t * c l r k = v t * c i r k
    simp_rw [spec]
    simp [ite_apply, ite_mul]
  have he := congrArg (fun y : Split a => (y j).val) (hinj (reconstruct h (decode a c z)))
  rw [hd] at he
  exact he.trans (spec j)

private lemma tight_live (h : CornerFormula a b c) (hn : Fintype.card ι = 14) (t : PencilIndex) :
    (∑ i, if live (a i) t then 1 else 0) = (12 : ℕ) := by
  classical
  have lo (q : PencilIndex) : 12 ≤ ∑ i, if live (a i) q then 1 else 0 := by
    simpa only [Finset.card_filter] using pencil_live h q
  have hi := Finset.sum_le_sum (fun (i : ι) (_ : i ∈ Finset.univ) => incidence (a i))
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hi
  have count : (∑ i, if full (a i) then (2 : ℕ) else 0) = 4 := by
    have h2 := (corner_lower14 h).2 hn
    rw [Finset.card_filter] at h2
    calc
      _ = ∑ i, 2 * (if full (a i) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> decide
      _ = 4 := by rw [← Finset.mul_sum, h2]; decide
  simp [count, hn] at hi
  apply Eq.symm
  apply (Finset.sum_eq_sum_iff_of_le (fun q _ => lo q)).mp _ t (Finset.mem_univ _)
  exact le_antisymm (Finset.sum_le_sum fun q _ => lo q) (by simpa using (show _ ≤ 108 by omega))

private lemma label_by_pencils : ∀ f g : Square2, (∀ t, live f t ↔ live g t) → f = g := by
  decide

private def dir : Fin 3 → Two := ![![1,0], ![0,1], ![1,1]]
private def rowGroup (f : Square2) (p : Fin 3) : Prop :=
  f ≠ 0 ∧ ∀ j, f j = 0 ∨ f j = dir p
private def second (f : Square2) : Prop := f 0 = 0 ∧ f 1 ≠ 0

private instance (f : Square2) (p : Fin 3) : Decidable (rowGroup f p) :=
  inferInstanceAs (Decidable (_ ∧ _))
private instance (f : Square2) : Decidable (second f) := inferInstanceAs (Decidable (_ ∧ _))

private lemma nonzero_label (h : CornerFormula a b c) (hn : Fintype.card ι = 14) (i : ι) :
    a i ≠ 0 := by
  classical
  intro hi
  let J := Finset.univ.erase i
  have hj : CornerFormula (fun j : J => a j) (fun j => b j) (fun j => c j) := by
    intro X Y
    rw [← h X Y, Finset.sum_coe_sort J (fun j => (pairing (a j) X * b j Y) • c j)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hji
    have he : j = i := by simpa [J] using hji
    simp [he, hi, pairing]
  have hh := (corner_lower14 hj).1
  simp [J, hn] at hh

private def dead (f : Square2) (t : PencilIndex) : ℕ := if live f t then 0 else 1

private lemma four_on_line (h : CornerFormula a b c) (hn : Fintype.card ι = 14)
    (τ : Fin 3 → PencilIndex) (tag : Square2 → Prop) [DecidablePred tag]
    (he : ∀ f ≠ 0, ∑ p, dead f (τ p) = (if full f then 1 else 0) + (if tag f then 1 else 0)) :
    (Finset.univ.filter (fun i => tag (a i))).card = 4 := by
  have hd (t : PencilIndex) : ∑ i, dead (a i) t = 2 := by
    have htotal : (∑ i, ((if live (a i) t then 1 else 0) + dead (a i) t)) = 14 := by
      have one (i : ι) : (if live (a i) t then 1 else 0) + dead (a i) t = 1 := by
        by_cases hl : live (a i) t <;> simp [hl, dead]
      simp [one, hn]
    rw [Finset.sum_add_distrib, tight_live h hn] at htotal
    omega
  have hh : (∑ i, ∑ p, dead (a i) (τ p)) = 6 := by rw [Finset.sum_comm]; simp [hd]
  simp_rw [fun i => he (a i) (nonzero_label h hn i)] at hh
  rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter, (corner_lower14 h).2 hn] at hh
  omega

private lemma group_four (h : CornerFormula a b c) (hn : Fintype.card ι = 14) (p : Fin 3) :
    (Finset.univ.filter (fun i => rowGroup (a i) p)).card = 4 :=
  four_on_line h hn (fun l => (l,p)) (fun f => rowGroup f p)
    ((by decide : ∀ p : Fin 3, ∀ f : Square2, f ≠ 0 → ∑ l : Fin 3, dead f (l,p) =
      (if full f then 1 else 0) + (if rowGroup f p then 1 else 0)) p)

private lemma second_four (h : CornerFormula a b c) (hn : Fintype.card ι = 14) :
    (Finset.univ.filter (fun i => second (a i))).card = 4 :=
  four_on_line h hn (fun p => (0,p)) second (by decide)

/-- X contains the first two inner coordinates, and u is A₁₃. The two pieces
of a B functional act on the top two rows Y and the third row w. -/
def ID28Formula (a : ι → Square2) (s : ι → K)
    (b : ι → Block →ₗ[K] K) (d : ι → Wide →ₗ[K] K) (c : ι → Block) : Prop :=
  ∀ (X : Square2) (u : K) (Y : Block) (w : Wide),
    ∑ i, ((pairing (a i) X + s i * u) * (b i Y + d i w)) • c i =
      X * Y + u • topRow w

variable {s : ι → K} {d : ι → Wide →ₗ[K] K}

private def readRows (d : ι → Wide →ₗ[K] K) (P : Finset ι) : Wide →ₗ[K] (P → K) :=
  LinearMap.pi fun i : P => d i

private lemma pivots (h : ID28Formula a s b d c) :
    ∃ P : Finset ι, Function.Bijective (readRows d P) := by
  classical
  let detects (P : Finset ι) := ∀ w : Wide, (∀ i ∈ P, d i w = 0) → w = 0
  have hall : detects Finset.univ := by
    intro w hw
    have he := h 0 1 0 w
    have ht : topRow w = 0 := by simpa [hw, eq_comm] using he
    exact congrFun ht 0
  obtain ⟨P, _, hP, hmin⟩ := exists_minimal_le_of_wellFoundedLT detects Finset.univ hall
  have unit (j : P) : ∃ w : Wide, readRows d P w = Pi.single j 1 := by
    have hn : ¬ detects (P.erase j) := fun he =>
      Finset.notMem_erase j.val P (hmin he (Finset.erase_subset _ _) j.property)
    unfold detects at hn
    push Not at hn
    obtain ⟨w, hw, hne⟩ := hn
    have hj : d j w ≠ 0 := by
      intro hz
      apply hne (hP w ?_)
      intro i hi
      by_cases he : i = j
      · simpa [he] using hz
      · exact hw i (Finset.mem_erase.mpr ⟨he, hi⟩)
    refine ⟨w, funext fun i => ?_⟩
    by_cases e : i = j
    · subst i
      simpa [readRows] using (show ∀ x : K, x ≠ 0 → x = 1 by decide) _ hj
    · simpa [readRows, Pi.single_eq_of_ne e] using
        hw i (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr e, i.property⟩)
  choose w hw using unit
  refine ⟨P, LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_), fun v => ?_⟩
  · intro x hx
    exact hP x fun i hi => congrFun hx ⟨i, hi⟩
  · refine ⟨∑ j, v j • w j, ?_⟩
    rw [map_sum]
    simp_rw [map_smul, hw]
    ext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]

omit [Fintype ι] in
private lemma pivot_card {P : Finset ι} (hp : Function.Bijective (readRows d P)) : P.card = 4 := by
  simpa [Wide] using (LinearEquiv.ofBijective (readRows d P) hp).finrank_eq.symm

private noncomputable def adjust (P : Finset ι) (hp : Function.Bijective (readRows d P)) (b : ι → Block →ₗ[K] K) :
    Block →ₗ[K] Wide := (LinearEquiv.ofBijective (readRows d P) hp).symm.toLinearMap.comp
      (LinearMap.pi fun j : P => b j)

omit [Fintype ι] in
private lemma adjusted_pivot {P : Finset ι} (hp : Function.Bijective (readRows d P)) (Y : Block) (i : P) :
    d i (adjust P hp b Y) = b i Y :=
  congrFun ((LinearEquiv.ofBijective (readRows d P) hp).apply_symm_apply (fun j : P => b j Y)) i

private lemma pivot_corner [DecidableEq ι] (h : ID28Formula a s b d c)
    {P : Finset ι} (hp : Function.Bijective (readRows d P)) :
    CornerFormula (fun i : ↥Pᶜ => a i) (fun i => b i - (d i).comp (adjust P hp b)) (fun i => c i) := by
  intro X Y
  have he := h X 0 Y (-(adjust P hp b Y))
  simp only [mul_zero, add_zero, map_neg, ← sub_eq_add_neg, zero_smul] at he
  simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  rw [← he, Finset.sum_coe_sort Pᶜ (fun i => (pairing (a i) X * (b i Y - d i (adjust P hp b Y))) • c i)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have hiP : i ∈ P := by simpa using hi
  simp [adjusted_pivot hp Y ⟨i, hiP⟩]

/-- Killing four independent third-row B coordinates leaves a square-corner
formula, for every possible choice of these coordinates. -/
theorem id28_lower18 (h : ID28Formula a s b d c) : 18 ≤ Fintype.card ι := by
  classical
  obtain ⟨P, hp⟩ := pivots h
  have h₁ := (corner_lower14 (pivot_corner h hp)).1
  have h₂ := pivot_card hp
  have h₃ := Finset.card_add_card_compl P
  rw [Fintype.card_coe] at h₁
  omega

private lemma nonpivot_card [DecidableEq ι] (hn : Fintype.card ι = 18) {P : Finset ι}
    (hp : Function.Bijective (readRows d P)) : Fintype.card ↥Pᶜ = 14 := by
  rw [Fintype.card_coe, Finset.card_compl, hn, pivot_card hp]

private noncomputable def pivotInput [DecidableEq ι] {P : Finset ι}
    (hp : Function.Bijective (readRows d P)) (j : P) : Wide :=
  (LinearEquiv.ofBijective (readRows d P) hp).symm (Pi.single j 1)

omit [Fintype ι] in
private lemma pivot_input_value [DecidableEq ι] {P : Finset ι}
    (hp : Function.Bijective (readRows d P)) (j i : P) :
    d i (pivotInput hp j) = if i = j then 1 else 0 := by
  simpa only [Pi.single_apply] using congrFun
    ((LinearEquiv.ofBijective (readRows d P) hp).apply_symm_apply (Pi.single j 1)) i

private lemma swap_pivot [DecidableEq ι] {P : Finset ι}
    (hp : Function.Bijective (readRows d P)) (j : P) {i : ι} (hi : i ∉ P)
    (hv : d i (pivotInput hp j) ≠ 0) :
    Function.Bijective (readRows d (insert i (P.erase j.val))) := by
  let Q := insert i (P.erase j.val)
  have hinj : Function.Injective (readRows d Q) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hz (k : ι) (hk : k ∈ Q) : d k x = 0 := congrFun hx ⟨k,hk⟩
    have he : x = d j x • pivotInput hp j := by
      apply hp.1
      funext k
      change d k x = d k (_ • _)
      rw [map_smul, pivot_input_value]
      by_cases hkj : k = j
      · simp [hkj]
      · simp [hkj, hz _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨Subtype.coe_ne_coe.mpr hkj, k.property⟩))]
    have he' := congrArg (d i) he
    rw [map_smul, hz i (Finset.mem_insert_self _ _), smul_eq_mul] at he'
    exact he.trans (by rw [(mul_eq_zero.mp he'.symm).resolve_right hv, zero_smul])
  have hc : Q.card = P.card := by
    rw [Finset.card_insert_of_notMem (fun he => hi (Finset.mem_of_mem_erase he)), Finset.card_erase_of_mem j.property]
    have := Finset.card_pos.mpr ⟨_, j.property⟩
    omega
  change Function.Bijective (readRows d Q)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_fin_fun, finrank_pi, Fintype.card_coe, hc, pivot_card hp])).mp hinj⟩

/-- In an eighteen-term formula every nonzero coefficient of a third-row
pivot relation joins two equal projected A labels. -/
private lemma pivot_same_label [DecidableEq ι] (h : ID28Formula a s b d c)
    (hn : Fintype.card ι = 18) {P : Finset ι} (hp : Function.Bijective (readRows d P))
    (j : P) {i : ι} (hi : i ∉ P) (hv : d i (pivotInput hp j) ≠ 0) : a i = a j := by
  apply label_by_pencils
  intro t
  let v (k : ι) : ℕ := if live (a k) t then 1 else 0
  have count {Q : Finset ι} (hq : Function.Bijective (readRows d Q)) :
      ∑ k ∈ Qᶜ, v k = 12 := by
    rw [← Finset.sum_coe_sort]
    exact tight_live (pivot_corner h hq) (nonpivot_card hn hq) t
  have e : ∑ k ∈ P, v k = ∑ k ∈ insert i (P.erase j.val), v k := by
    have e₁ := Finset.sum_add_sum_compl P v
    have e₂ := Finset.sum_add_sum_compl (insert i (P.erase j.val)) v
    rw [count hp] at e₁
    rw [count (swap_pivot hp j hi hv)] at e₂
    omega
  rw [Finset.sum_insert (fun he => hi (Finset.mem_of_mem_erase he))] at e
  have e' := Finset.sum_erase_add P v j.property
  have he : v i = v j := by omega
  by_cases hx : live (a i) t <;> by_cases hy : live (a j) t <;> simp_all [v]

private def widthTest (b : Block →ₗ[K] K) (v : Two) : Wide →ₗ[K] K :=
  b.comp (show Wide →ₗ[K] Block from {
    toFun := innerRow v
    map_add' := by intro w y; ext t k; simp [innerRow, mul_add]
    map_smul' := by intro u w; ext t k; simp [innerRow, mul_left_comm] })

private lemma row_second : ∀ f : Square2, second f → ∀ u : Two, rowAction f u = u 1 • f 1 := by decide
private lemma second_mem {f : Square2} (hf : second f) : f 1 ∈ LinearMap.range (rowAction f) :=
  ⟨![0,1], by simp [row_second f hf]⟩

private lemma group_mem {f : Square2} {p : Fin 3} (hf : rowGroup f p) :
    dir p ∈ LinearMap.range (rowAction f) :=
  (by decide : ∀ (f : Square2) (p : Fin 3), rowGroup f p → ∃ u, rowAction f u = dir p) f p hf

private lemma second_off (h : CornerFormula a b c) (hn : Fintype.card ι = 14)
    {i j : ι} (hj : second (a j)) (hji : j ≠ i) {v : Two} (hv : v ∈ LinearMap.range (rowAction (a i))) :
    widthTest (b j) v (c i 1) = 0 := by
  classical
  have he := corner_dual h hn i j v hv
  rw [if_neg hji, row_second _ hj] at he
  exact (smul_eq_zero.mp he).resolve_right hj.2

private lemma second_self (h : CornerFormula a b c) (hn : Fintype.card ι = 14)
    {i : ι} (hi : second (a i)) : widthTest (b i) (a i 1) (c i 1) = 1 := by
  classical
  have he := corner_dual h hn i i _ (second_mem hi)
  rw [if_pos rfl, row_second _ hi] at he
  exact (by decide : ∀ (v : Two) (t : K), v ≠ 0 → t • v = v → t = 1) _ _ hi.2 he

/-- For a fixed pure second-row tag, the second output rows of its C factors
are independent. A combination supported in the first output row vanishes. -/
private lemma second_lift (h : CornerFormula a b c) (hn : Fintype.card ι = 14)
    {f : Square2} (hf : second f) (u : ι → K) (hu : ∀ i, u i ≠ 0 → a i = f)
    {w : Wide} (hw : ∑ i, u i • c i = topRow w) : w = 0 := by
  classical
  have hz (j : ι) : u j = 0 := by
    by_contra hj
    have hjf := hu j hj
    let T : Block →ₗ[K] K := (widthTest (b j) (f 1)).comp (LinearMap.proj 1)
    have he := congrArg T hw
    rw [map_sum] at he
    simp only [map_smul, smul_eq_mul] at he
    have step (i : ι) : u i * T (c i) = if i = j then u j else 0 := by
      change u i * widthTest (b j) (f 1) (c i 1) = _
      by_cases e : i = j
      · subst i
        rw [← hjf, second_self h hn (hjf ▸ hf : second (a j)), if_pos rfl, mul_one]
      · rw [if_neg e]
        by_cases hz : u i = 0
        · simp [hz]
        · have hif := hu i hz
          have hv : f 1 ∈ LinearMap.range (rowAction (a i)) := by rw [hif]; exact second_mem hf
          rw [second_off h hn (hjf ▸ hf) (Ne.symm e) hv, mul_zero]
    simp only [step, Finset.sum_ite_eq', Finset.mem_univ, if_true] at he
    exact hj (he.trans (map_zero (widthTest (b j) (f 1))))
  simp only [hz, zero_smul, Finset.sum_const_zero] at hw
  exact congrFun hw.symm 0

private lemma no_second_pivot [DecidableEq ι] (h : ID28Formula a s b d c)
    (hn : Fintype.card ι = 18) {P : Finset ι} (hp : Function.Bijective (readRows d P)) (j : P) :
    ¬ second (a j) := by
  intro hj
  obtain ⟨X, hX⟩ := (by decide : ∀ (f : Square2) (t : K), second f → ∃ X, pairing f X = t) _ (s j) hj
  let w := pivotInput hp j
  let u (i : ι) := (pairing (a i) X + s i) * d i w
  have hall : ∑ i, u i • c i = topRow w := by simpa [u] using h X 1 0 w
  have hz : w = 0 := by
    apply second_lift (pivot_corner h hp) (nonpivot_card hn hp) hj (fun i : ↥Pᶜ => u i)
    · intro i hu
      exact pivot_same_label h hn hp j (Finset.mem_compl.mp i.property) (right_ne_zero_of_mul hu)
    · rw [Finset.sum_coe_sort Pᶜ (fun i => u i • c i), ← hall]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hP : i ∈ P := by simpa using hi
      change ((pairing (a i) X + s i) * d (⟨i,hP⟩ : P) (pivotInput hp j)) • c i = 0
      rw [pivot_input_value]
      split_ifs with he
      · have hji : i = j := congrArg Subtype.val he
        simp [hji, hX, CharTwo.add_self_eq_zero]
      · simp
  have he := pivot_input_value hp j j
  change d j w = _ at he
  simp [hz] at he

/-- At equality every pure second-row corner label retains its original
B functional when the third inner coordinate is eliminated. -/
private theorem second_third_zero (h : ID28Formula a s b d c) (hn : Fintype.card ι = 18)
    {i : ι} (hi : second (a i)) : d i = 0 := by
  classical
  obtain ⟨P,hp⟩ := pivots h
  have hiP : i ∉ P := fun hm => no_second_pivot h hn hp ⟨i,hm⟩ hi
  have hz (j : P) : d i (pivotInput hp j) = 0 := by
    by_contra hv
    exact no_second_pivot h hn hp j ((pivot_same_label h hn hp j hiP hv) ▸ hi)
  apply LinearMap.ext
  intro w
  change d i w = 0
  have he : w = ∑ j : P, d j w • pivotInput hp j := by
    apply hp.1
    funext l
    change d l w = d l _
    simp [map_sum, pivot_input_value, smul_eq_mul, mul_ite]
  rw [he, map_sum]
  simp [hz]

private def unit (r : Fin 2) : Two := Pi.single r 1

private lemma row_unit : ∀ (f : Square2) (r : Fin 2), rowAction f (unit r) = f r := by decide
private lemma dir_ne : ∀ p, dir p ≠ 0 := by decide
private lemma group_not_full : ∀ f p, rowGroup f p → ¬ full f := by decide
private lemma second_not_full : ∀ f, second f → ¬ full f := by decide

private lemma anchors (h : CornerFormula a b c) (hn : Fintype.card ι = 14) :
    ∃ m : Fin 2 → ι, Function.Injective m ∧ ∀ l, full (a (m l)) := by
  classical
  let J := Finset.univ.filter fun i => full (a i)
  have hc : Fintype.card J = Fintype.card (Fin 2) := by
    rw [Fintype.card_coe, Fintype.card_fin]; exact (corner_lower14 h).2 hn
  let e := (Fintype.equivOfCardEq hc).symm
  exact ⟨fun l => (e l).val, Subtype.val_injective.comp e.injective,
    fun l => (Finset.mem_filter.mp (e l).property).2⟩

private def readDual (f : Square2) (b : Block →ₗ[K] K) (v : Two) : Block →ₗ[K] Two :=
  (rowAction f).comp (LinearMap.pi fun r => (widthTest b v).comp (LinearMap.proj r))

variable {m : Fin 2 → ι}

private lemma anchor_off (h : CornerFormula a b c) (hn : Fintype.card ι = 14)
    {j i : ι} (hj : full (a j)) (hji : j ≠ i) {v : Two} (hv : v ∈ LinearMap.range (rowAction (a i)))
    (r : Fin 2) : widthTest (b j) v (c i r) = 0 := by
  classical
  have he := corner_dual h hn i j v hv
  rw [if_neg hji, ← map_zero (rowAction (a j))] at he
  exact congrFun ((full_iff_inj _).mp hj he) r

private lemma anchor_response (h : CornerFormula a b c) (hn : Fintype.card ι = 14)
    {i : ι} (hi : full (a i)) (v : Two) :
    rowAction (a i) (fun r => widthTest (b i) v (c i r)) = v := by
  classical
  simpa only [if_pos rfl] using corner_dual h hn i i v ((full_iff_onto _).mp hi v)

private def anchorRead (a : ι → Square2) (b : ι → Block →ₗ[K] K) (m : Fin 2 → ι)
    (l r : Fin 2) : Wide →ₗ[K] K := widthTest (b (m l)) (a (m l) r)

private lemma anchor_coords (h : CornerFormula a b c) (hn : Fintype.card ι = 14)
    (hm : Function.Injective m) (hf : ∀ l, full (a (m l))) (l r k t : Fin 2) :
    anchorRead a b m l r (c (m k) t) = if l = k ∧ r = t then 1 else 0 := by
  by_cases e : l = k
  · subst k
    have he := anchor_response h hn (hf l) (a (m l) r)
    rw [← row_unit (a (m l)) r] at he
    have hh := congrFun ((full_iff_inj _).mp (hf l) he) t
    rw [row_unit] at hh
    simpa [anchorRead, unit, Pi.single_apply, eq_comm] using hh
  · rw [if_neg (fun he => e he.1)]
    exact anchor_off h hn (hf l) (fun z => e (hm z)) ((full_iff_onto _).mp (hf k) _) t

private lemma width_expansion (h : CornerFormula a b c) (hn : Fintype.card ι = 14)
    (hm : Function.Injective m) (hf : ∀ l, full (a (m l))) (w : Wide) :
    w = ∑ l, ∑ r, anchorRead a b m l r w • c (m l) r := by
  let read : Wide →ₗ[K] (Fin 2 → Two) := LinearMap.pi fun l => LinearMap.pi (anchorRead a b m l)
  have right (z : Fin 2 → Two) : read (∑ l, ∑ r, z l r • c (m l) r) = z := by
    funext l r
    change anchorRead a b m l r _ = _
    fin_cases l <;> fin_cases r <;> simp [anchor_coords h hn hm hf]
  have hsur : Function.Surjective read := fun z => ⟨_, right z⟩
  have hinj : Function.Injective read := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Wide, Two, finrank_pi_fintype])).mpr hsur
  exact hinj (right (read w)).symm

private def anchorTests (b : ι → Block →ₗ[K] K) (m : Fin 2 → ι) (p : Fin 3) : Wide →ₗ[K] Two :=
  LinearMap.pi fun l => widthTest (b (m l)) (dir p)

private lemma tests_onto (h : CornerFormula a b c) (hn : Fintype.card ι = 14)
    (hm : Function.Injective m) (hf : ∀ l, full (a (m l))) (p : Fin 3) :
    Function.Surjective (anchorTests b m p) := by
  classical
  have units (l : Fin 2) : ∃ r : Fin 2, widthTest (b (m l)) (dir p) (c (m l) r) = 1 := by
    by_contra! hz
    have he : (fun r => widthTest (b (m l)) (dir p) (c (m l) r)) = 0 :=
      funext fun r => (by decide : ∀ x : K, x ≠ 1 → x = 0) _ (hz r)
    have hh := anchor_response h hn (hf l) (dir p)
    rw [he, map_zero] at hh
    exact dir_ne p hh.symm
  choose r hr using units
  have spec (l k : Fin 2) : widthTest (b (m l)) (dir p) (c (m k) (r k)) = if l = k then 1 else 0 := by
    by_cases e : l = k
    · subst k; simpa using hr l
    · rw [if_neg e]
      exact anchor_off h hn (hf l) (fun z => e (hm z)) ((full_iff_onto _).mp (hf k) _) _
  intro z
  refine ⟨∑ l, z l • c (m l) (r l), funext fun l => ?_⟩
  change widthTest (b (m l)) (dir p) _ = _
  fin_cases l <;> simp [spec]

/-- The four C factors with a given inner row direction span the matrices
whose two rows vanish on the two corresponding anchor tests. -/
private lemma group_span (h : CornerFormula a b c) (hn : Fintype.card ι = 14)
    (hm : Function.Injective m) (hf : ∀ l, full (a (m l))) (p : Fin 3) :
    let G := Finset.univ.filter (fun i => rowGroup (a i) p)
    let L : Block →ₗ[K] (Fin 2 → Two) := LinearMap.pi fun r => (anchorTests b m p).comp (LinearMap.proj r)
    LinearMap.range (Fintype.linearCombination K (fun i : G => c i)) = LinearMap.ker L := by
  classical
  intro G L
  let C := Fintype.linearCombination K (fun i : G => c i)
  have mem (i : G) : rowGroup (a i) p := (Finset.mem_filter.mp i.property).2
  have hle : LinearMap.range C ≤ LinearMap.ker L := by
    rintro _ ⟨z, rfl⟩
    change L (∑ i : G, z i • c i) = 0
    have hz (i : G) : L (c i) = 0 := by
      funext r l
      have hne : m l ≠ i := fun e => group_not_full _ _ (mem i) (e ▸ hf l)
      exact anchor_off h hn (hf l) hne (group_mem (mem i)) r
    simp [map_sum, hz]
  have hinj : Function.Injective C := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    change ∑ i : G, z i • c i = 0 at hz
    funext j
    let D := readDual (a j) (b j) (dir p)
    have eval (i : G) : D (c i) = if j = i then dir p else 0 := by
      simpa only [Subtype.coe_inj] using corner_dual h hn i.val j.val _ (group_mem (mem i))
    have he := congrArg D hz
    simp [map_sum, eval, smul_ite] at he
    exact he.resolve_right (dir_ne p)
  have hsur : Function.Surjective L := by
    intro z
    choose w hw using fun r => tests_onto h hn hm hf p (z r)
    exact ⟨fun r => w r, funext hw⟩
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [LinearMap.finrank_range_of_inj hinj, finrank_pi, Fintype.card_coe, group_four h hn p]
  have hd := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, dim_block] at hd
  have h4 : finrank K (Fin 2 → Two) = 4 := by simp [Two, finrank_pi_fintype]
  omega

private lemma second_kills (h : CornerFormula a b c) (hn : Fintype.card ι = 14)
    (hm : Function.Injective m) (hf : ∀ l, full (a (m l))) {j : ι} (hj : second (a j))
    {p : Fin 3} (hp : dir p ≠ a j 1) {w : Wide} (hw : anchorTests b m p w = 0) :
    widthTest (b j) (dir p) w = 0 := by
  classical
  let G := Finset.univ.filter (fun i => rowGroup (a i) p)
  let L : Block →ₗ[K] (Fin 2 → Two) := LinearMap.pi fun r => (anchorTests b m p).comp (LinearMap.proj r)
  let Z : Block := ![0,w]
  have hZ : Z ∈ LinearMap.range (Fintype.linearCombination K (fun i : G => c i)) := by
    rw [group_span h hn hm hf]
    change L Z = 0
    funext r
    fin_cases r
    · exact map_zero (anchorTests b m p)
    · exact hw
  obtain ⟨z,hz⟩ := hZ
  let D : Block →ₗ[K] K := (widthTest (b j) (dir p)).comp (LinearMap.proj 1)
  have kill (i : G) : D (c i) = 0 := by
    have hi := (Finset.mem_filter.mp i.property).2
    apply second_off h hn hj _ (group_mem hi)
    intro e
    have hi' : rowGroup (a j) p := e ▸ hi
    exact hp ((hi'.2 1).resolve_left hj.2).symm
  change ∑ i : G, z i • c i = Z at hz
  have he := congrArg D hz
  simpa [map_sum, kill, eq_comm] using he

private lemma second_anchor_zero (h : CornerFormula a b c) (hn : Fintype.card ι = 14)
    {j i : ι} (hj : second (a j)) (hi : full (a i)) (v : Two) :
    widthTest (b j) v (c i 1) = 0 :=
  second_off h hn hj (fun e => second_not_full _ hj (e ▸ hi)) ((full_iff_onto _).mp hi v)

private lemma second_constraint (h : CornerFormula a b c) (hn : Fintype.card ι = 14)
    (hm : Function.Injective m) (hf : ∀ l, full (a (m l))) {j : ι} (hj : second (a j))
    (l : Fin 2) (p : Fin 3) (hp : dir p ≠ a j 1) (hr : dir p ≠ a (m l) 0) :
    widthTest (b j) (dir p) (c (m l) 0) = 0 := by
  let θ := widthTest (b (m l)) (dir p)
  have h1 : θ (c (m l) 1) = 1 :=
    (by decide : ∀ (f : Square2) (u : Two) (p : Fin 3), rowAction f u = dir p →
      dir p ≠ f 0 → u 1 = 1) _ _ p (anchor_response h hn (hf l) _) hr
  let w := c (m l) 0 - θ (c (m l) 0) • c (m l) 1
  have hw : anchorTests b m p w = 0 := by
    funext k
    change widthTest (b (m k)) (dir p) w = 0
    by_cases e : k = l
    · subst k
      change θ (c (m l) 0 - _ • _) = 0
      simp [h1]
    · have he (r : Fin 2) := anchor_off h hn (hf k) (fun z => e (hm z))
          ((full_iff_onto _).mp (hf l) (dir p)) r
      simp [w, he]
  have he := second_kills h hn hm hf hj hp hw
  simpa [w, second_anchor_zero h hn hj (hf l)] using he

private lemma test_expand (g : Block →ₗ[K] K) (v : Two) (w : Wide) :
    widthTest g v w = dotProduct (fun t => widthTest g (unit t) w) v := by
  have h : innerRow v w = ∑ t, v t • innerRow (unit t) w := by
    ext r k
    fin_cases r <;> simp [innerRow, unit, Matrix.smul_apply]
  change g (innerRow v w) = _
  rw [h, map_sum]
  simp [dotProduct, widthTest, smul_eq_mul, mul_comm]

private def signature (g : Block →ₗ[K] K) (c : ι → Block) (m : Fin 2 → ι) : Square2 :=
  fun l t => widthTest g (unit t) (c (m l) 0)

private lemma second_expansion (h : CornerFormula a b c) (hn : Fintype.card ι = 14)
    (hm : Function.Injective m) (hf : ∀ l, full (a (m l))) {i : ι} (hi : second (a i))
    (v : Two) (w : Wide) :
    widthTest (b i) v w =
      ∑ l, anchorRead a b m l 0 w * dotProduct (signature (b i) c m l) v := by
  conv_lhs => rw [width_expansion h hn hm hf w]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [Fin.sum_univ_two, second_anchor_zero h hn hi (hf l), mul_zero, add_zero, test_expand]
  rfl

private def allowed (rows F : Square2) : Prop :=
  ∃ q : Fin 3, ∀ (p : Fin 3) (l : Fin 2), dir p ≠ dir q → dir p ≠ rows l → dotProduct (F l) (dir p) = 0

private instance (rows F : Square2) : Decidable (allowed rows F) :=
  by unfold allowed; infer_instance

private lemma second_allowed (h : CornerFormula a b c) (hn : Fintype.card ι = 14)
    (hm : Function.Injective m) (hf : ∀ l, full (a (m l))) {i : ι} (hi : second (a i)) :
    allowed (fun l => a (m l) 0) (signature (b i) c m) := by
  obtain ⟨q,hq⟩ := (by decide : ∀ v : Two, v ≠ 0 → ∃ q, dir q = v) _ hi.2
  refine ⟨q,fun p l hp hr => ?_⟩
  rw [hq] at hp
  exact (test_expand _ _ _).symm.trans (second_constraint h hn hm hf hi l p hp hr)

private def widthKey (F : Square2) : Fin 3 := if F 0 = 0 then 1 else if F 1 = 0 then 0 else 2
private def perp (v : Two) : Two := ![v 1, v 0]
private def simpleCode (w u : Two) : Square2 := fun l t => w l * u t

/-- A mixed signature for distinct anchor rows is unique. In all remaining
cases its key gives the common width of its two inner-coordinate rows. -/
private lemma width_cases : ∀ rows F : Square2, (∀ l, rows l ≠ 0) → allowed rows F →
    if widthKey F = 2 ∧ rows 0 ≠ rows 1 then F = ![perp (rows 1), perp (rows 0)]
    else ∃ u, F = simpleCode (dir (widthKey F)) u := by decide

private def widthLine (a : ι → Square2) (b : ι → Block →ₗ[K] K) (m : Fin 2 → ι)
    (w : Two) : Wide →ₗ[K] K := ∑ l, w l • anchorRead a b m l 0

/-- Two different second-row slots have the same nonzero pure B width.
The coefficient in the first slot of the formula is the matrix label a. -/
private theorem corner_repeat (h : CornerFormula a b c) (hn : Fintype.card ι = 14) :
    ∃ i j : ι, i ≠ j ∧ second (a i) ∧ second (a j) ∧
      ∃ width : Wide →ₗ[K] K, width ≠ 0 ∧ ∃ u v : Two, u ≠ 0 ∧ v ≠ 0 ∧
        (∀ t w, b i (innerRow (unit t) w) = u t * width w) ∧
        (∀ t w, b j (innerRow (unit t) w) = v t * width w) := by
  classical
  obtain ⟨m,hm,hf⟩ := anchors h hn
  let J := Finset.univ.filter (fun i => second (a i))
  let code (i : J) := signature (b i) c m
  let rows : Square2 := fun l => a (m l) 0
  have mem (i : J) : second (a i) := (Finset.mem_filter.mp i.property).2
  have inj : Function.Injective code := by
    intro i j he
    by_contra hne
    have eqTest (v : Two) (w : Wide) : widthTest (b i) v w = widthTest (b j) v w := by
      rw [second_expansion h hn hm hf (mem i), second_expansion h hn hm hf (mem j)]
      exact congrArg (fun F : Square2 => ∑ l, anchorRead a b m l 0 w * dotProduct (F l) v) he
    have hh := eqTest (a i 1) (c i 1)
    rw [second_self h hn (mem i), second_off h hn (mem j) (Subtype.coe_ne_coe.mpr (Ne.symm hne))
      (second_mem (mem i))] at hh
    exact one_ne_zero hh
  have hcard : Fintype.card (Fin 3) < Fintype.card J := by
    rw [Fintype.card_fin, Fintype.card_coe, second_four h hn]; decide
  obtain ⟨i,j,hij,hkey⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : J => widthKey (code i)) hcard
  let k := widthKey (code i)
  have spec (z : J) := width_cases rows (code z) (fun l => (hf l).1) (second_allowed h hn hm hf (mem z))
  have good : ¬ (k = 2 ∧ rows 0 ≠ rows 1) := by
    intro he
    have hi := spec i
    have hj := spec j
    rw [if_pos he] at hi
    rw [← hkey, if_pos he] at hj
    exact hij (inj (hi.trans hj.symm))
  have factor (z : J) (hk : widthKey (code z) = k) : ∃ u, code z = simpleCode (dir k) u := by
    have hh := spec z
    rwa [hk, if_neg good] at hh
  let width := widthLine a b m (dir k)
  have width_ne : width ≠ 0 := by
    obtain ⟨l,hl⟩ := Function.ne_iff.mp (dir_ne k)
    have he : width (c (m l) 0) = dir k l := by
      change (∑ l', dir k l' • anchorRead a b m l' 0) _ = _
      fin_cases l <;> simp [anchor_coords h hn hm hf]
    intro hz
    exact hl (he.symm.trans (by rw [hz]; rfl))
  have realize (z : J) (hk : widthKey (code z) = k) :
      ∃ u : Two, u ≠ 0 ∧ ∀ t w, b z (innerRow (unit t) w) = u t * width w := by
    obtain ⟨u,hu⟩ := factor z hk
    have useCode (v : Two) (w : Wide) : widthTest (b z) v w =
        ∑ l, anchorRead a b m l 0 w * dotProduct (simpleCode (dir k) u l) v :=
      (second_expansion h hn hm hf (mem z) v w).trans
        (congrArg (fun F : Square2 => ∑ l, anchorRead a b m l 0 w * dotProduct (F l) v) hu)
    refine ⟨u,?_,fun t w => ?_⟩
    · intro hzero
      have hh := useCode (a z 1) (c z 1)
      simp [second_self h hn (mem z), hzero, simpleCode, dotProduct] at hh
    · change widthTest (b z) (unit t) w = _
      rw [useCode]
      change _ = u t * (widthLine a b m (dir k)) w
      simp [unit, widthLine, simpleCode]
      ring
  obtain ⟨u,hu,hui⟩ := realize i rfl
  obtain ⟨v,hv,hvj⟩ := realize j hkey.symm
  exact ⟨i,j,Subtype.coe_ne_coe.mpr hij,mem i,mem j,width,width_ne,u,v,hu,hv,hui,hvj⟩

/-- At length eighteen the repeated width is witnessed by two nonzero
rank-one B terms whose third rows both vanish. -/
theorem id28_repeated_functional (h : ID28Formula a s b d c) (hn : Fintype.card ι = 18) :
    ∃ i j : ι, i ≠ j ∧ d i = 0 ∧ d j = 0 ∧
      ∃ width : Wide →ₗ[K] K, width ≠ 0 ∧ ∃ u v : Two, u ≠ 0 ∧ v ≠ 0 ∧
        (∀ t w, b i (innerRow (Pi.single t 1) w) = u t * width w) ∧
        (∀ t w, b j (innerRow (Pi.single t 1) w) = v t * width w) := by
  classical
  obtain ⟨P,hp⟩ := pivots h
  obtain ⟨i,j,hij,hi,hj,width,hw,u,v,hu,hv,hui,hvj⟩ :=
    corner_repeat (pivot_corner h hp) (nonpivot_card hn hp)
  have hdi := second_third_zero h hn hi
  have hdj := second_third_zero h hn hj
  refine ⟨i,j,Subtype.coe_ne_coe.mpr hij,hdi,hdj,width,hw,u,v,hu,hv,?_,?_⟩
  · simpa [hdi, unit] using hui
  · simpa [hdj, unit] using hvj

abbrev Left := Matrix (Fin 2) (Fin 3) K
abbrev Right := Matrix (Fin 3) (Fin 4) K

def matrixPair {r t : Type*} [Fintype r] [Fintype t] (a X : Matrix r t K) : K :=
  ∑ j, dotProduct (a j) (X j)

/-- Matrix multiplication on the physical hyperplane A₂₃ = 0.
Outputs use the ordinary two-by-four order. -/
def ComputesID28 (A : ι → Left) (B : ι → Right) (C : ι → Block) : Prop :=
  ∀ X : Left, X 1 2 = 0 → ∀ Y : Right,
    ∑ i, (matrixPair (A i) X * matrixPair (B i) Y) • C i = X * Y

/-- A nonzero rank-one B coefficient with the specified width direction. -/
def PureBWidth (B : Right) (w : Wide) : Prop := w ≠ 0 ∧ ∃ z : Vec, z ≠ 0 ∧ B = lineMap z w

def NoRepeatedPureBWidth (B : ι → Right) : Prop :=
  ∀ i j w, PureBWidth (B i) w → PureBWidth (B j) w → i = j

private def rightCore (B : Right) : Block →ₗ[K] K where
  toFun Y := ∑ t : Fin 2, dotProduct (B t.castSucc) (Y t)
  map_add' X Y := by
    change (∑ t : Fin 2, dotProduct (B t.castSucc) (X t + Y t)) = _
    simp only [dotProduct_add, Finset.sum_add_distrib]
  map_smul' r Y := by
    change (∑ t : Fin 2, dotProduct (B t.castSucc) (r • Y t)) = r * _
    simp only [dotProduct_smul, smul_eq_mul, Finset.mul_sum]

private def rightExtra (B : Right) : Wide →ₗ[K] K where
  toFun := dotProduct (B 2)
  map_add' := by simp
  map_smul' := by simp

private lemma split_formula {A : ι → Left} {B : ι → Right} {C : ι → Block}
    (h : ComputesID28 A B C) :
    ID28Formula (fun i j t => A i j t.castSucc) (fun i => A i 0 2)
      (fun i => rightCore (B i)) (fun i => rightExtra (B i)) C := by
  intro X u Y w
  let X' : Left := ![![X 0 0, X 0 1, u], ![X 1 0, X 1 1, 0]]
  let Y' : Right := ![Y 0, Y 1, w]
  have hA (i : ι) : matrixPair (A i) X' = pairing (fun j t => A i j t.castSucc) X + A i 0 2 * u := by
    simp [matrixPair, pairing, dotProduct, X', Fin.sum_univ_succ]
    ring
  have hB (i : ι) : matrixPair (B i) Y' = rightCore (B i) Y + rightExtra (B i) w := by
    simp [matrixPair, rightCore, rightExtra, Fin.sum_univ_succ, Y', add_assoc]
  have hout : X' * Y' = X * Y + u • topRow w := by
    ext j k
    change (X' * Y') j k = (X * Y) j k + u * topRow w j k
    simp only [Matrix.mul_apply]
    have top0 : topRow w 0 = w := rfl
    have top1 : topRow w 1 = 0 := rfl
    fin_cases j <;> simp [X', Y', Fin.sum_univ_succ, top0, top1, add_assoc]
  simpa only [hA, hB, hout] using h X' rfl Y'

private lemma functional_width {B : Right} {width : Wide →ₗ[K] K} (hw : width ≠ 0)
    {u : Two} (hu : u ≠ 0) (he : rightExtra B = 0)
    (hb : ∀ t w, rightCore B (innerRow (Pi.single t 1) w) = u t * width w) :
    PureBWidth B (fun k => width (Pi.single k 1)) := by
  let w : Wide := fun k => width (Pi.single k 1)
  have hw' : w ≠ 0 := by
    intro hz
    apply hw
    apply LinearMap.ext
    intro x
    have hx : x = ∑ k, x k • Pi.single k (1 : K) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
    rw [hx, map_sum]
    simp_rw [map_smul, show ∀ k, width (Pi.single k 1) = 0 from fun k => congrFun hz k]
    simp
  let z : Vec := ![u 0, u 1, 0]
  have hz : z ≠ 0 := by
    intro h
    apply hu
    funext t
    fin_cases t
    · exact congrFun h 0
    · exact congrFun h 1
  refine ⟨hw',z,hz,?_⟩
  have upper (t : Fin 2) (k : Fin 4) : B t.castSucc k = u t * w k := by
    have hh := hb t (Pi.single k 1)
    fin_cases t <;> simpa [rightCore, innerRow, Pi.single_apply, dotProduct, mul_ite, w] using hh
  have lower (k : Fin 4) : B 2 k = 0 := by
    have hh := LinearMap.congr_fun he (Pi.single k 1)
    simpa [rightExtra] using hh
  ext t k
  fin_cases t
  · exact upper 0 k
  · exact upper 1 k
  · simpa [z, lineMap] using lower k

/-- Every eighteen-term ID28 decomposition repeats a pure B width, including
formulas obtained by arbitrary lifts and changes of basis within a label. -/
theorem id28_repeats_width {A : ι → Left} {B : ι → Right} {C : ι → Block}
    (h : ComputesID28 A B C) (hn : Fintype.card ι = 18) :
    ∃ i j : ι, i ≠ j ∧ ∃ w, PureBWidth (B i) w ∧ PureBWidth (B j) w := by
  obtain ⟨i,j,hij,hi,hj,width,hw,u,v,hu,hv,hui,hvj⟩ := id28_repeated_functional (split_formula h) hn
  exact ⟨i,j,hij,_,functional_width hw hu hi hui,functional_width hw hv hj hvj⟩

/-- Marked lower bound for the rank-one-normal hyperplane of the
two-by-three by three-by-four product over the binary field. -/
theorem id28_marked_lower19 {A : ι → Left} {B : ι → Right} {C : ι → Block}
    (h : ComputesID28 A B C) (hm : NoRepeatedPureBWidth B) : 19 ≤ Fintype.card ι := by
  have hlo := id28_lower18 (split_formula h)
  by_contra! hlt
  obtain ⟨i,j,hij,w,hi,hj⟩ := id28_repeats_width h (by omega)
  exact hij (hm i j w hi hj)

private def slotMatrix {n : ℕ} (D : (Fin n → Wide) →ₗ[K] Word) (i : Fin 27) :
    Matrix (Fin n) (Fin 4) K := fun r k => D (Matrix.single r k 1) i

private lemma slot_pair {n : ℕ} (D : (Fin n → Wide) →ₗ[K] Word) (i : Fin 27)
    (Y : Matrix (Fin n) (Fin 4) K) : matrixPair (slotMatrix D i) Y = D Y i := by
  let cell (r : Fin n) (k : Fin 4) : Fin n → Wide := Matrix.single r k 1
  have he : (∑ r, ∑ k, Y r k • cell r k) = Y := by
    change (∑ r, ∑ k, Y r k • Matrix.single r k (1 : K)) = Y
    simpa [Matrix.smul_single] using Matrix.sum_sum_single Y
  conv_rhs => rw [← he]
  simp only [matrixPair, slotMatrix, cell, dotProduct, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma physical_minor {A : RowLabels} {B : Code} {C : RowOutput →ₗ[K] Word} {J : Slots}
    (h : RowMinor A B C J (rowHyperplane rowRankOneNormal)) :
    ComputesID28 (fun i : J => A i) (fun i => slotMatrix B i) (fun i => slotMatrix C i) := by
  intro X hx Y
  have hX : X ∈ rowHyperplane rowRankOneNormal := by
    change rowPair rowRankOneNormal X = 0
    simpa using hx
  rw [Finset.sum_coe_sort J (fun i => (matrixPair (A i) X * matrixPair (slotMatrix B i) Y) • slotMatrix C i)]
  ext r k
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, slot_pair]
  refine (h X hX Y (Matrix.single r k 1)).trans ?_
  simp [rowTensor, Matrix.single_apply, ite_and, mul_ite, Matrix.mul_apply]

private lemma physical_mark {B : Code} (hB : lineOne B) (J : Slots) :
    NoRepeatedPureBWidth (fun i : J => slotMatrix B i) := by
  intro i j w hi hj
  by_contra hne
  have vanish (q : J) (hq : PureBWidth (slotMatrix B q) w) {Y : Rect} (hy : Y ∈ colCut w) :
      B Y q = 0 := by
    obtain ⟨_,z,_,hz⟩ := hq
    change B (Matrix.of Y) q = 0
    rw [← slot_pair B q (Matrix.of Y), hz]
    change (∑ t, dotProduct (z t • w) (Y t)) = 0
    apply Finset.sum_eq_zero
    intro t _
    rw [smul_dotProduct, dotProduct_comm w, ((mem_widthPlane w w Y).mp hy t).1, smul_zero]
  have hc := hB w hi.1 {i.val,j.val} (by
    intro Y hy k hk
    have hk' : k = i.val ∨ k = j.val := by
      simpa only [Finset.mem_compl, not_not, Finset.mem_insert, Finset.mem_singleton] using hk
    rcases hk' with rfl | rfl
    · exact vanish i hi hy
    · exact vanish j hj hy)
  rw [Finset.card_pair (Subtype.coe_ne_coe.mpr hne)] at hc
  omega

/-- The canonical rank-one branch in the project's marked row-minor interface. -/
theorem rowPointAt_rankOneNormal : RowPointAt rowRankOneNormal := by
  intro A B C J hb hm
  simpa only [Fintype.card_coe] using id28_marked_lower19 (physical_minor hm) (physical_mark hb J)

/-- The marked bound transported to every two-by-three normal of matrix rank one. -/
theorem rowPointAt_of_rank_one {f : RowBox} (hr : (Matrix.of f).rank = 1) : RowPointAt f := by
  have hf : f ≠ 0 := by
    rintro rfl
    change (0 : Left).rank = 1 at hr
    simp at hr
  obtain ⟨L,P,he | he⟩ := row_normal_orbit hf
  · intro A B C J hb hm
    exact rowPointAt_rankOneNormal _ _ _ J (lineOne_inner hb P) (rowMinor_change L P he hm)
  · have hr₂ := Matrix.rank_submatrix_le (Matrix.of rowRankTwoNormal) id (Fin.castSucc (n := 2))
    have e : (Matrix.of rowRankTwoNormal).submatrix id (Fin.castSucc (n := 2)) = 1 := by decide
    rw [e, Matrix.rank_one, Fintype.card_fin] at hr₂
    have hP : IsUnit P.valᵀ.det := by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
    rw [he, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hP,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp L.isUnit)] at hr
    omega

end Lower28.MarkedCorner
