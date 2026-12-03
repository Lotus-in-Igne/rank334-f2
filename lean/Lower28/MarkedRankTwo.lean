module
public import Lower28.RowOrbits
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The rank-two-normal two-row hyperplane

The five slice coordinates use the rect4 flag basis `1, 2, 24, 44, 8`.
The proof works in the span of the left-output products. A three-dimensional
restriction of type 11, 13, 17 or 19 needs sixteen products. The 94 coordinate
instances give triple-occupancy caps of two at length eighteen. The finite
certificate has 39 splits, 66 covering bounds, 12 inconsistent branches and
one terminal profile.

In that profile the three normals 8, 12 and 20 occur twice. Restricting the
field pencil to each of its three nonzero directions leaves exactly sixteen
products. The four outputs for each nonzero label on the common column are
nonzero and pairwise distinct, since each pair agrees on a pencil restriction
where the surviving products are independent. Their three spans have dimension
at least three apiece. Projection to the common column puts those spans in
direct sum inside the eight-dimensional output. This excludes length eighteen
even with unrestricted right factors.
-/

@[expose] public section

namespace Lower28.MarkedRankTwo

open Submodule Module
open scoped BigOperators Matrix

abbrev O := Wide × Wide
abbrev Pair := O × O
abbrev Triple := Pair × O

private noncomputable abbrev rk {V : Type} [AddCommGroup V] [Module K V] (U : Submodule K V) :=
  Module.finrank K U

private theorem dimW : Module.finrank K Wide = 4 := by simp [Wide]
private theorem dimO : Module.finrank K O = 8 := by simp [O, Module.finrank_prod]

private def axisMap : O →ₗ[K] Pair := LinearMap.inl K O O
private def second : Pair →ₗ[K] O := LinearMap.snd K O O
private def short : Triple →ₗ[K] Pair := LinearMap.fst K Pair O
private def lastMap : O →ₗ[K] Triple := LinearMap.inr K Pair O

private def simple (x : Pair) : Prop := x.1 = 0 ∨ x.2 = 0 ∨ x.1 = x.2

private def firstFibre (D : Submodule K Pair) := D.comap axisMap
private def secondImage (D : Submodule K Pair) := D.map second

private theorem axis_mem {D : Submodule K Pair} {x : O} :
    x ∈ firstFibre D ↔ (x, (0 : O)) ∈ D := Iff.rfl

private theorem second_mem {D : Submodule K Pair} {x : Pair} (h : x ∈ D) :
    x.2 ∈ secondImage D := ⟨x, h, rfl⟩

private theorem fibre_rank (D : Submodule K Pair) :
    rk (firstFibre D) + rk (secondImage D) = rk D := by
  let f := second.domRestrict D
  let g : firstFibre D →ₗ[K] D :=
    (axisMap.domRestrict (firstFibre D)).codRestrict D (fun x => x.property)
  have hg : Function.Injective g := fun _ _ h =>
    Subtype.ext (congrArg (fun z : D => z.val.1) h)
  have he : LinearMap.range g = LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · intro hx
      have hz : x.val.2 = 0 := hx
      have he : (x.val.1, (0 : O)) = x.val := Prod.ext rfl hz.symm
      exact ⟨⟨x.val.1, axis_mem.mpr (he ▸ x.property)⟩, Subtype.ext he⟩
  have hr := f.finrank_range_add_finrank_ker
  rw [← he, LinearMap.finrank_range_of_inj hg, LinearMap.range_domRestrict] at hr
  exact (Nat.add_comm ..).trans hr

private theorem first_mem_sup {S : Set Pair} (hs : ∀ x ∈ S, simple x)
    {x : Pair} (hx : x ∈ span K S) :
    x.1 ∈ firstFibre (span K S) ⊔ secondImage (span K S) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    rcases hs x h with he | he | he
    · rw [he]; exact zero_mem _
    · apply mem_sup_left
      exact axis_mem.mpr (show (x.1, (0 : O)) ∈ span K S by
        simpa only [← he] using subset_span h)
    · rw [he]; exact mem_sup_right (second_mem (subset_span h))
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact smul_mem _ a hx

private theorem total_rank {S : Set Pair} (hs : ∀ x ∈ S, simple x)
    (full : ∀ U : Submodule K O,
      (∀ x ∈ span K S, x.1 ∈ U ∧ x.2 ∈ U) → U = ⊤) :
    8 + rk (firstFibre (span K S) ⊓ secondImage (span K S)) = rk (span K S) := by
  let D := span K S
  have htop : firstFibre D ⊔ secondImage D = ⊤ :=
    full _ (fun _ hx => ⟨first_mem_sup hs hx, mem_sup_right (second_mem hx)⟩)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (firstFibre D) (secondImage D)
  rw [htop, finrank_top, dimO] at h
  exact h.trans (fibre_rank D)

private theorem outer_full {D : Submodule K Pair}
    (ho : ∀ w : Wide, ((w, 0), (0, w)) ∈ D) (U : Submodule K O)
    (h : ∀ x ∈ D, x.1 ∈ U ∧ x.2 ∈ U) : U = ⊤ := by
  apply top_unique
  rintro ⟨u,v⟩ _
  simpa using U.add_mem (h _ (ho u)).1 (h _ (ho v)).2

private theorem outer_bound {S : Set Pair} (hs : ∀ x ∈ S, simple x)
    (ho : ∀ w : Wide, ((w, 0), (0, w)) ∈ span K S) : 8 ≤ rk (span K S) := by
  have := total_rank hs (outer_full ho)
  omega

/-! On the Jordan pencil the second evaluation has image and kernel containing
the same four-space. On the field pencil all three evaluations are onto. -/

private theorem jordan_bound {S : Set Pair} (hs : ∀ x ∈ S, simple x)
    (hj : ∀ u v : Wide, ((u,v),(v,0)) ∈ span K S) : 12 ≤ rk (span K S) := by
  let D := span K S
  have hr := total_rank hs (by
    intro U hu
    apply top_unique
    rintro ⟨u,v⟩ _
    exact (hu _ (hj u v)).1)
  let L := LinearMap.inl K Wide Wide
  have hL : LinearMap.range L ≤ firstFibre D ⊓ secondImage D := by
    rintro _ ⟨w, rfl⟩
    exact ⟨axis_mem.mpr (hj w 0), second_mem (hj 0 w)⟩
  have hl := Submodule.finrank_mono hL
  rw [LinearMap.finrank_range_of_inj (LinearMap.inl_injective), dimW] at hl
  change 4 ≤ rk (firstFibre (span K S) ⊓ secondImage (span K S)) at hl
  omega

private def thirdEval : Pair →ₗ[K] O := LinearMap.fst K O O + second

private theorem field_bound {S : Set Pair} (hs : ∀ x ∈ S, simple x)
    (hf : ∀ u v : Wide, ((u,v),(v,u+v)) ∈ span K S) : 12 ≤ rk (span K S) := by
  classical
  let D := span K S
  let maps : Fin 3 → Pair →ₗ[K] O := ![LinearMap.fst K O O, second, thirdEval]
  let R (k : Fin 3) := (maps k).domRestrict D
  have ht (k : Fin 3) : LinearMap.range (R k) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨u,v⟩
    fin_cases k
    · exact ⟨⟨_, hf u v⟩, rfl⟩
    · refine ⟨⟨_, hf (v-u) u⟩, ?_⟩
      change (u, v-u+u) = (u,v)
      simp
    · refine ⟨⟨_, hf v (u+v)⟩, ?_⟩
      change (v+(u+v), (u+v)+(v+(u+v))) = (u,v)
      ext k <;> change _ = _ <;> simp only [Pi.add_apply, add_left_comm (v k) (u k) (v k),
        CharTwo.add_self_eq_zero, add_zero, add_comm (u k + v k) (u k), CharTwo.add_cancel_left]
  let N (k : Fin 3) := LinearMap.ker (R k)
  have rn (k : Fin 3) : 8 + rk (N k) = rk D := by
    have h := (R k).finrank_range_add_finrank_ker
    rwa [ht, finrank_top, dimO] at h
  let V := N 0 ⊔ N 1 ⊔ N 2
  have htop : V = ⊤ := by
    apply top_unique
    rintro ⟨x,hx⟩ _
    suffices x ∈ V.map D.subtype by
      obtain ⟨y,hy,he⟩ := this
      exact (Subtype.ext he : y = ⟨x,hx⟩) ▸ hy
    apply (show span K S ≤ V.map D.subtype from span_le.mpr ?_) hx
    intro x hx
    let z : D := ⟨x,subset_span hx⟩
    refine ⟨z, ?_, rfl⟩
    rcases hs _ hx with h | h | h
    · exact mem_sup_left (mem_sup_left (show z ∈ N 0 from h))
    · exact mem_sup_left (mem_sup_right (show z ∈ N 1 from h))
    · apply mem_sup_right
      change x.1+x.2 = 0
      rw [h]
      ext k <;> exact CharTwo.add_self_eq_zero _
  have hab := Submodule.finrank_sup_add_finrank_inf_eq (N 0) (N 1)
  have habc := Submodule.finrank_sup_add_finrank_inf_eq (N 0 ⊔ N 1) (N 2)
  change rk V + _ = _ at habc
  rw [htop, rk, finrank_top] at habc
  have h0 := rn 0
  have h1 := rn 1
  have h2 := rn 2
  change 12 ≤ rk D
  dsimp only [rk] at *
  omega


private def pairSet (U : Submodule K Triple) := U.map short

private theorem extension_bound {D : Submodule K Triple} {V : Type}
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (g : V →ₗ[K] Triple) (hg : Function.Injective g) (hD : LinearMap.range g ≤ D)
    (hz : ∀ v, short (g v) = 0) :
    rk (pairSet D) + Module.finrank K V ≤ rk D := by
  let p := short.domRestrict D
  let t : V →ₗ[K] D := g.codRestrict D (fun x => hD ⟨x,rfl⟩)
  have ht : Function.Injective t := fun _ _ e => hg (congrArg Subtype.val e)
  have he : LinearMap.range t ≤ LinearMap.ker p := by
    rintro _ ⟨v,rfl⟩
    exact hz v
  have h := Submodule.finrank_mono he
  rw [LinearMap.finrank_range_of_inj ht] at h
  have hr := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hr
  exact (Nat.add_le_add_left h _).trans_eq hr

private def inputModel (m : Fin 4) (s t u : Wide) : Triple :=
  match m with
  | 0 => (((s,0),(0,s)),(t,u))
  | 1 => (((s,t),(t,0)),(u,0))
  | 2 => (((s,t),(t,0)),(0,u))
  | 3 => (((s,t),(t,s+t)),(u,0))

private theorem model_bound {S : Set Triple} (hs : ∀ x ∈ S, simple x.1)
    (m : Fin 4) (hm : ∀ s t u, inputModel m s t u ∈ span K S) :
    16 ≤ rk (span K S) := by
  let U := span K S
  let P := short '' S
  have he : pairSet U = span K P := Submodule.map_span ..
  have hp : ∀ x ∈ P, simple x := by rintro _ ⟨x,hx,rfl⟩; exact hs x hx
  have mem (s t u : Wide) : (inputModel m s t u).1 ∈ span K P :=
    he ▸ (show _ ∈ pairSet U from ⟨_, hm s t u, rfl⟩)
  change 16 ≤ rk U
  fin_cases m
  · have h := extension_bound lastMap LinearMap.inr_injective
      (D := U) (by rintro _ ⟨⟨t,u⟩,rfl⟩; exact hm 0 t u) (fun _ => rfl)
    rw [he, dimO] at h
    have hlo := outer_bound hp (fun s => mem s 0 0)
    omega
  · let g := lastMap.comp (LinearMap.inl K Wide Wide)
    have h := extension_bound g (LinearMap.inr_injective.comp LinearMap.inl_injective)
      (D := U) (by rintro _ ⟨t,rfl⟩; exact hm 0 0 t) (fun _ => rfl)
    rw [he, dimW] at h
    have hlo := jordan_bound hp (fun s t => mem s t 0)
    omega
  · let g := lastMap.comp (LinearMap.inr K Wide Wide)
    have h := extension_bound g (LinearMap.inr_injective.comp LinearMap.inr_injective)
      (D := U) (by rintro _ ⟨t,rfl⟩; exact hm 0 0 t) (fun _ => rfl)
    rw [he, dimW] at h
    have hlo := jordan_bound hp (fun s t => mem s t 0)
    omega
  · let g := lastMap.comp (LinearMap.inl K Wide Wide)
    have h := extension_bound g (LinearMap.inr_injective.comp LinearMap.inl_injective)
      (D := U) (by rintro _ ⟨t,rfl⟩; exact hm 0 0 t) (fun _ => rfl)
    rw [he, dimW] at h
    have hlo := field_bound hp (fun s t => mem s t 0)
    omega


abbrev Label := Fin 32
abbrev Column := Fin 8

def dotMask (x y : Nat) : Bool :=
  let z := x &&& y
  xor (xor (xor (xor (z.testBit 0) (z.testBit 1)) (z.testBit 2)) (z.testBit 3)) (z.testBit 4)

def twoBits (a b : Bool) : Fin 4 :=
  ⟨a.toNat + 2*b.toNat, by cases a <;> cases b <;> decide⟩

def bit (m : Nat) (i : Nat) : K := if m.testBit i then 1 else 0

/-- Multiplication by the physical matrix with rows
`(x₀,x₃,x₂)` and `(x₁,x₂+x₃+x₄,x₃)`, evaluated on one binary input column. -/
def columnValue (x : Label) (y : Column) : Fin 4 := twoBits
  (xor (xor (x.val.testBit 0 && y.val.testBit 0) (x.val.testBit 3 && y.val.testBit 1))
    (x.val.testBit 2 && y.val.testBit 2))
  (xor (xor (x.val.testBit 1 && y.val.testBit 0)
      (dotMask x.val 28 && y.val.testBit 1)) (x.val.testBit 3 && y.val.testBit 2))

def paint (v : Fin 4) (w : Wide) : O := (bit v.val 0 • w, bit v.val 1 • w)

def product (a : Label) (c : O) (x : Label) : O :=
  if dotMask a.val x.val then c else 0

/-- Containment of the right-coordinate slices in the span of the left-output products.
Each of the four spectator columns can be tested individually by taking a unit width. -/
def Spans {ι : Type} (a : ι → Label) (c : ι → O) : Prop :=
  ∀ y : Column, ∀ w : Wide, (fun x => paint (columnValue x y) w) ∈
    span K (Set.range fun s => product (a s) (c s))

private structure Flag where
  kind : Fin 4
  x : Label
  y : Label
  z : Label
  out : Fin 16
  s : Column
  t : Column
  u : Column
  i : Label
  j : Label
  k : Label
  deriving Inhabited

private def act (p : Fin 16) (v : Fin 4) : Fin 4 :=
  twoBits (dotMask p.val v.val) (dotMask (p.val / 4) v.val)

private def twist (p : Fin 16) : O →ₗ[K] O :=
  (bit p.val 0 • LinearMap.fst K Wide Wide + bit p.val 1 • LinearMap.snd K Wide Wide).prod
  (bit p.val 2 • LinearMap.fst K Wide Wide + bit p.val 3 • LinearMap.snd K Wide Wide)

private theorem twist_paint (p : Fin 16) (v : Fin 4) (w : Wide) :
    twist p (paint v w) = paint (act p v) w := by
  have h : ∀ (p : Fin 16) (v : Fin 4) (j : Fin 2),
      bit p.val (2*j.val) * bit v.val 0 + bit p.val (2*j.val+1) * bit v.val 1 =
      bit (act p v).val j.val := by decide +kernel
  ext1
  · change bit p.val 0 • (bit v.val 0 • w) + bit p.val 1 • (bit v.val 1 • w) = _
    rw [smul_smul, smul_smul, ← add_smul]
    exact congrArg (· • w) (h p v 0)
  · change bit p.val 2 • (bit v.val 0 • w) + bit p.val 3 • (bit v.val 1 • w) = _
    rw [smul_smul, smul_smul, ← add_smul]
    exact congrArg (· • w) (h p v 1)

private def chart (g : Flag) : (Label → O) →ₗ[K] Triple :=
  (((twist g.out).comp (LinearMap.proj g.x)).prod
    ((twist g.out).comp (LinearMap.proj g.y))).prod ((twist g.out).comp (LinearMap.proj g.z))

private def codes (g : Flag) (v : Column) : Fin 4 × Fin 4 × Fin 4 :=
  (act g.out (columnValue g.x v), act g.out (columnValue g.y v), act g.out (columnValue g.z v))

private def axisCodes (m : Fin 4) : (Fin 4 × Fin 4 × Fin 4) ×
    (Fin 4 × Fin 4 × Fin 4) × (Fin 4 × Fin 4 × Fin 4) :=
  match m with
  | 0 => ((1,2,0),(0,0,1),(0,0,2))
  | 1 => ((1,0,0),(2,1,0),(0,0,1))
  | 2 => ((1,0,0),(2,1,0),(0,0,2))
  | 3 => ((1,2,0),(2,3,0),(0,0,1))

private def chartOK (g : Flag) : Prop :=
  (codes g g.s, codes g g.t, codes g g.u) = axisCodes g.kind ∧
  ∀ f : Label, f = 0 ∨ f = g.i ∨ f = g.j ∨ f = g.k ↔
    dotMask f.val g.x.val = false ∧ dotMask f.val g.y.val = false ∧ dotMask f.val g.z.val = false

private instance (g : Flag) : Decidable (chartOK g) := inferInstanceAs (Decidable (_ ∧ _))

private def painted (v : Fin 4 × Fin 4 × Fin 4) (w : Wide) : Triple :=
  ((paint v.1 w, paint v.2.1 w), paint v.2.2 w)

private theorem chart_slice (g : Flag) (v : Column) (w : Wide) :
    chart g (fun x => paint (columnValue x v) w) = painted (codes g v) w := by
  change ((twist g.out (paint (columnValue g.x v) w), twist g.out (paint (columnValue g.y v) w)),
    twist g.out (paint (columnValue g.z v) w)) = _
  simp only [twist_paint]; rfl

private theorem model_sum (m : Fin 4) (s t u : Wide) :
    painted (axisCodes m).1 s + painted (axisCodes m).2.1 t +
      painted (axisCodes m).2.2 u = inputModel m s t u := by
  fin_cases m <;> simp [axisCodes, painted, paint, bit, inputModel, Prod.mk_add_mk, Nat.testBit]

private def live (g : Flag) (f : Label) : Bool :=
  dotMask f.val g.x.val || dotMask f.val g.y.val || dotMask f.val g.z.val

private def slots {ι : Type} [Fintype ι] (g : Flag) (a : ι → Label) :=
  Finset.univ.filter fun s => live g (a s)

private def vec {ι : Type} [Fintype ι] (g : Flag) (a : ι → Label) (c : ι → O)
    (s : slots g a) := chart g (product (a s.val) (c s.val))

private theorem chart_model {ι : Type} [Fintype ι] {a : ι → Label} {c : ι → O}
    (h : Spans a c) (g : Flag) (hg : chartOK g) :
    ∀ s t u, inputModel g.kind s t u ∈ span K (Set.range (vec g a c)) := by
  let I := slots g a
  let v := vec g a c
  let S := Set.range v
  have hmap : (span K (Set.range fun s => product (a s) (c s))).map (chart g) ≤ span K S := by
    rw [Submodule.map_span]
    apply span_le.mpr
    rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
    by_cases hi : s ∈ I
    · exact subset_span ⟨⟨s,hi⟩,rfl⟩
    · have hz : live g (a s) = false := by simpa [I, slots] using hi
      obtain ⟨⟨hx,hy⟩,hz⟩ := Bool.or_eq_false_iff.mp hz |>.imp_left Bool.or_eq_false_iff.mp
      have he : chart g (product (a s) (c s)) = 0 := by
        simp [chart, product, hx,hy,hz]
      rw [he]; exact zero_mem _
  have mem (y : Column) (w : Wide) : painted (codes g y) w ∈ span K S := by
    rw [← chart_slice]
    exact hmap ⟨_, h y w, rfl⟩
  intro s t u
  rw [← model_sum, ← hg.1]
  exact add_mem (add_mem (mem g.s s) (mem g.t t)) (mem g.u u)

private theorem chart_simple {ι : Type} [Fintype ι] (g : Flag) (a : ι → Label) (c : ι → O) :
    ∀ x ∈ Set.range (vec g a c), simple x.1 := by
  rintro _ ⟨i,rfl⟩
  change simple (twist _ (product _ _ _), twist _ (product _ _ _))
  unfold product
  split <;> split <;> simp_all [simple]

private theorem chart_rank {ι : Type} [Fintype ι] {a : ι → Label} {c : ι → O}
    (h : Spans a c) (g : Flag) (hg : chartOK g) :
    16 ≤ rk (span K (Set.range (vec g a c))) :=
  model_bound (chart_simple g a c) g.kind (chart_model h g hg)

private theorem chart_lower {ι : Type} [Fintype ι] {a : ι → Label} {c : ι → O}
    (h : Spans a c) (g : Flag) (hg : chartOK g) : 16 ≤ (slots g a).card := by
  have hv := finrank_range_le_card (R := K) (vec g a c)
  rw [Fintype.card_coe] at hv
  exact (chart_rank h g hg).trans hv

private def flags : Array Flag := #[
  ⟨0,1,2,24,9,1,2,4,4,24,28⟩,
  ⟨0,1,2,12,9,1,2,6,12,16,28⟩,
  ⟨0,1,2,8,9,1,6,4,4,16,20⟩,
  ⟨0,1,2,4,9,1,4,2,8,16,24⟩,
  ⟨1,9,18,2,6,4,6,7,4,9,13⟩,
  ⟨1,12,20,1,9,2,6,1,2,28,30⟩,
  ⟨1,8,16,2,6,4,6,1,1,4,5⟩,
  ⟨1,14,21,1,9,2,6,7,10,22,28⟩,
  ⟨1,4,28,3,13,6,2,1,3,24,27⟩,
  ⟨1,5,31,3,13,6,2,5,15,23,24⟩,
  ⟨2,12,20,3,11,2,4,1,3,28,31⟩,
  ⟨2,5,31,2,13,6,2,5,5,24,29⟩,
  ⟨2,6,31,21,14,5,7,3,15,17,30⟩,
  ⟨2,17,2,28,7,6,7,4,12,21,25⟩,
  ⟨2,14,21,3,11,2,4,7,7,27,28⟩,
  ⟨2,13,20,16,9,1,5,3,2,9,11⟩,
  ⟨2,14,21,31,11,5,3,7,10,17,27⟩,
  ⟨2,7,28,20,14,1,3,7,3,21,22⟩,
  ⟨2,17,2,20,6,2,1,4,8,21,29⟩,
  ⟨2,22,1,18,9,4,3,2,8,18,26⟩,
  ⟨2,5,31,20,14,3,1,5,10,23,29⟩,
  ⟨2,5,31,18,13,3,7,5,5,18,23⟩,
  ⟨2,11,18,3,7,4,2,3,4,19,23⟩,
  ⟨2,9,18,31,7,3,5,7,9,18,27⟩,
  ⟨2,4,28,21,14,7,5,1,2,25,27⟩,
  ⟨2,14,21,16,9,5,1,7,7,10,13⟩,
  ⟨2,7,28,2,13,6,2,7,13,21,24⟩,
  ⟨2,6,31,2,13,6,2,3,9,17,24⟩,
  ⟨2,17,2,21,6,2,5,4,8,17,25⟩,
  ⟨2,8,16,1,6,4,6,1,2,4,6⟩,
  ⟨2,9,18,20,6,3,1,7,9,22,31⟩,
  ⟨2,22,1,28,11,6,7,2,14,20,26⟩,
  ⟨2,8,16,21,6,5,7,1,2,5,7⟩,
  ⟨2,12,20,31,11,3,5,1,3,29,30⟩,
  ⟨2,11,18,28,7,7,1,3,13,23,26⟩,
  ⟨2,4,28,1,14,6,4,1,2,24,26⟩,
  ⟨2,29,3,16,13,4,5,6,7,11,12⟩,
  ⟨2,22,1,16,9,4,1,2,6,8,14⟩,
  ⟨2,15,21,18,9,7,3,5,5,19,22⟩,
  ⟨2,8,16,3,7,4,2,1,3,4,7⟩,
  ⟨2,14,21,2,9,2,6,7,13,17,28⟩,
  ⟨2,10,16,28,7,1,7,5,1,14,15⟩,
  ⟨2,29,3,21,14,2,7,6,7,19,20⟩,
  ⟨2,12,20,18,9,3,7,1,1,30,31⟩,
  ⟨2,10,16,20,6,1,3,5,1,10,11⟩,
  ⟨2,15,21,28,11,7,1,5,15,22,25⟩,
  ⟨2,10,16,3,7,4,2,5,4,11,15⟩,
  ⟨2,8,16,31,7,5,3,1,3,5,6⟩,
  ⟨2,6,31,1,14,6,4,3,6,24,30⟩,
  ⟨2,4,28,18,13,7,3,1,1,26,27⟩,
  ⟨2,9,18,3,7,4,2,7,4,27,31⟩,
  ⟨2,15,21,3,11,2,4,5,15,19,28⟩,
  ⟨2,7,28,16,13,1,5,7,3,13,14⟩,
  ⟨2,29,3,20,14,2,1,6,11,20,31⟩,
  ⟨2,7,28,1,14,6,4,7,14,22,24⟩,
  ⟨2,11,18,1,6,4,6,3,4,26,30⟩,
  ⟨2,9,18,1,6,4,6,7,4,18,22⟩,
  ⟨2,4,28,2,13,6,2,1,1,24,25⟩,
  ⟨2,5,31,1,14,6,4,5,10,18,24⟩,
  ⟨2,6,31,16,13,5,1,3,6,9,15⟩,
  ⟨2,15,21,2,9,2,6,5,5,25,28⟩,
  ⟨2,17,2,31,7,6,3,4,12,17,29⟩,
  ⟨2,13,20,2,9,2,6,3,9,21,28⟩,
  ⟨2,13,20,3,11,2,4,3,11,23,28⟩,
  ⟨2,22,1,31,11,6,5,2,6,18,20⟩,
  ⟨2,10,16,1,6,4,6,5,4,10,14⟩,
  ⟨2,11,18,21,6,7,5,3,13,19,30⟩,
  ⟨2,29,3,18,13,4,3,6,12,19,31⟩,
  ⟨2,13,20,28,11,1,7,3,2,21,23⟩,
  ⟨2,12,20,2,9,2,6,1,1,28,29⟩,
  ⟨3,7,9,31,14,6,3,7,6,27,29⟩,
  ⟨3,6,11,28,14,6,7,3,14,23,25⟩,
  ⟨3,6,11,3,14,6,4,3,7,16,23⟩,
  ⟨3,5,10,28,14,6,1,5,15,21,26⟩,
  ⟨3,7,9,3,14,6,4,7,11,16,27⟩,
  ⟨3,7,9,1,9,4,2,7,6,16,22⟩,
  ⟨3,4,8,3,14,6,4,1,3,16,19⟩,
  ⟨3,6,11,2,7,2,6,3,9,16,25⟩,
  ⟨3,4,8,18,7,3,7,1,1,18,19⟩,
  ⟨3,7,9,16,7,5,1,7,6,11,13⟩,
  ⟨3,7,9,20,9,3,2,7,11,22,29⟩,
  ⟨3,6,11,1,9,4,2,3,14,16,30⟩,
  ⟨3,4,8,1,9,4,2,1,2,16,18⟩,
  ⟨3,6,11,21,9,7,2,3,7,25,30⟩,
  ⟨3,6,11,16,7,1,5,3,7,9,14⟩,
  ⟨3,7,9,2,7,2,6,7,13,16,29⟩,
  ⟨3,5,10,3,14,6,4,5,15,16,31⟩,
  ⟨3,4,8,2,7,2,6,1,1,16,17⟩,
  ⟨3,5,10,1,9,4,2,5,10,16,26⟩,
  ⟨3,5,10,2,7,2,6,5,5,16,21⟩,
  ⟨3,4,8,31,14,6,5,1,3,17,18⟩,
  ⟨3,5,10,18,7,7,3,5,5,26,31⟩,
  ⟨3,4,8,21,9,5,2,1,2,17,19⟩,
  ⟨3,5,10,20,9,1,2,5,10,21,31⟩]

private def flag (i : Fin 94) : Flag := flags[i.val]!

set_option maxRecDepth 8192 in
private theorem flags_ok : ∀ i : Fin 94, chartOK (flag i) := by decide +kernel

private def profile (f : Label) : ℕ :=
  if f ∈ ([8,12,20] : List Label) then 2 else
  if f ∈ ([1,2,3,5,9,10,13,15,22,23,27,30] : List Label) then 1 else 0

private theorem three_cases {n : ℕ} (h : n ≤ 2) : n = 0 ∨ n = 1 ∨ n = 2 := by omega

/-- A split fixes one multiplicity. A cover sums selected line inequalities.
A terminal comparison supplies one line per coordinate to sharpen its upper bound. -/
private inductive Cert where
  | split (i : Label) (zero one two : Cert)
  | cover (lines : List (Fin 94))
  | clash (line : Fin 94)
  | terminal (line : Label → Fin 94)

private abbrev State := Label → Option ℕ
private def low (s : State) (i : Label) := (s i).getD 0
private def high (s : State) (i : Label) := (s i).getD (if i = 0 then 0 else 2)
private def agrees (s : State) (m : Label → ℕ) := ∀ i, low s i ≤ m i ∧ m i ≤ high s i
private def lineSum (m : Label → ℕ) (r : Fin 94) :=
  m (flag r).i + m (flag r).j + m (flag r).k

private def upper (s : State) (r : Fin 94) (i : Label) :=
  let g := flag r
  min (high s i)
    (if i = g.i then 2 - low s g.j - low s g.k
     else if i = g.j then 2 - low s g.i - low s g.k
     else if i = g.k then 2 - low s g.i - low s g.j else 2)

private def incidence (r : Fin 94) (i : Label) : ℕ :=
  (if (flag r).i = i then 1 else 0) + (if (flag r).j = i then 1 else 0) +
    (if (flag r).k = i then 1 else 0)
private def weight (rs : List (Fin 94)) (i : Label) : ℕ := (rs.map (incidence · i)).sum

private theorem incidence_sum (m : Label → ℕ) (r : Fin 94) :
    (∑ i, incidence r i * m i) = lineSum m r := by
  simp [incidence, lineSum, add_mul, ite_mul, Finset.sum_add_distrib]

private theorem budget (m : Label → ℕ) (hc : ∀ r, lineSum m r ≤ 2) (rs : List (Fin 94)) :
    (∑ i, weight rs i * m i) ≤ 2 * rs.length := by
  induction rs with
  | nil => simp [weight]
  | cons r rs ih =>
    simp only [weight, List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib,
      incidence_sum, List.length_cons]
    have := hc r
    change lineSum m r + (∑ i, weight rs i * m i) ≤ _
    omega

private def passes : Cert → State → Bool
  | .split i a b c, s => passes a (Function.update s i (some 0)) &&
      passes b (Function.update s i (some 1)) && passes c (Function.update s i (some 2))
  | .clash r, s => decide (2 < lineSum (low s) r)
  | .terminal t, s => decide (∀ i, upper s (t i) i ≤ profile i)
  | .cover rs, s => decide (2*rs.length + (∑ i, if weight rs i = 0 then high s i else 0) <
      18 + ∑ i, (weight rs i - 1) * low s i)

private theorem passes_sound (m : Label → ℕ) (ht : (∑ i, m i) = 18)
    (hc : ∀ r, lineSum m r ≤ 2) (hb : ∀ i, m i ≤ 2) (t : Cert) (s : State)
    (ha : agrees s m) (hp : passes t s = true) : ∀ i, m i ≤ profile i := by
  induction t generalizing s with
  | split i a b c ia ib ic =>
    have hps := Bool.and_eq_true_iff.mp hp
    have hup : agrees (Function.update s i (some (m i))) m := by
      intro j
      by_cases he : j = i
      · subst j; simp [low,high]
      · simpa [low,high,he,Function.update_of_ne] using ha j
    rcases three_cases (hb i) with e | e | e
    · rw [e] at hup; exact ia _ hup (Bool.and_eq_true_iff.mp hps.1).1
    · rw [e] at hup; exact ib _ hup (Bool.and_eq_true_iff.mp hps.1).2
    · rw [e] at hup; exact ic _ hup hps.2
  | clash r =>
    have h : 2 < lineSum (low s) r := of_decide_eq_true hp
    have h' := hc r
    have h₁ := (ha (flag r).i).1
    have h₂ := (ha (flag r).j).1
    have h₃ := (ha (flag r).k).1
    simp only [lineSum] at h h'
    omega
  | terminal f =>
    have hh : ∀ i, upper s (f i) i ≤ profile i := of_decide_eq_true hp
    intro i
    refine le_trans ?_ (hh i)
    unfold upper
    apply le_min (ha i).2
    have h := hc (f i)
    have h₁ := (ha (flag (f i)).i).1
    have h₂ := (ha (flag (f i)).j).1
    have h₃ := (ha (flag (f i)).k).1
    unfold lineSum at h
    split_ifs with hA hB hC
    · calc m i = _ := congrArg m hA
           _ ≤ _ := by omega
    · calc m i = _ := congrArg m hB
           _ ≤ _ := by omega
    · calc m i = _ := congrArg m hC
           _ ≤ _ := by omega
    · exact hb i
  | cover rs =>
    have hs : 2 * rs.length + (∑ i, if weight rs i = 0 then high s i else 0) <
        18 + ∑ i, (weight rs i - 1) * low s i := of_decide_eq_true hp
    have pt (i : Label) : m i + (weight rs i - 1) * low s i ≤
        weight rs i * m i + (if weight rs i = 0 then high s i else 0) := by
      cases hw : weight rs i with
      | zero => simpa using (ha i).2
      | succ n =>
        simp only [Nat.add_one_sub_one, Nat.succ_ne_zero, if_false, add_zero, Nat.succ_mul]
        have := Nat.mul_le_mul_left n (ha i).1
        omega
    have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pt i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ht] at total
    have := budget m hc rs
    omega

private def certificate : Cert :=

    (.split 16
    (.split 4
    (.split 24
    (.split 28
    (.split 6
    (.split 7
    (.split 17
    (.split 21
    (.split 26
    (.split 11
    (.split 19
    (.split 14
    (.split 18
    (.split 25
    (.split 29
    (.split 31
    (.split 1
    (.split 2 (.cover [16,17,4,21,12]) (.cover [7,52,9,32,15,24,5]) (.cover [7,32,15,68,24,5]))
    (.split 5 (.cover [4,17,68,44,41,49,43])
    (.split 9 (.cover [25,32,47,41,38,21,49,43]) (.terminal ![0,0,15,47,0,0,0,0,0,0,44,0,0,4,0,41,0,0,0,0,0,0,30,21,0,0,0,23,0,0,43,0]) (.cover [15,47,44,4,59,30,21,23,43])) (.clash 6)) (.cover [4,17,6,44,41,49,43])) (.cover [34,5,43,10,91,30,93,67,86,53,30,50]) (.cover [34,43,10,91,30,93,67,86,53,30,50,43])) (.cover [15,53,9,69,33,11,18,20,61,85,80,70,33]) (.cover [15,69,33,11,18,20,61,85,80,20,70,33])) (.cover [10,20,4,24,57,60,28,13,45,45,83]) (.cover [10,57,24,60,28,77,13,45,45,71,24,83])) (.cover [12,13,85,30,21,78,82,90,19,58,64,23]) (.cover [12,78,82,90,21,19,23,58,64,56,21,23])) (.cover [11,23,67,5,41,52,37,65,31,54,71,71]) (.cover [11,41,52,37,84,65,52,41,31,54,71,71,81])) (.cover [16,18,71,30,66,78,92,76,38,67,51,42]) (.cover [16,78,92,76,38,67,66,51,78,42,38,22,66,67])) (.cover [19,33,38,71,15,44,36,79,46,53,74,53]) (.cover [19,44,15,15,44,36,79,46,53,80,63,74,80,53])) (.cover [45,15,67,33,49,19,31,34,35,91,88,55]) (.cover [80,49,35,91,19,88,34,31,73,19,31,34,49,55,91]))
    (.split 1 (.cover [23,31,66,80,13,68,17,89,18,93,73,93]) (.cover [31,13,17,18,43,44,68,6,62,26,41,78,78,49]) (.cover [17,68,6,18,62,44,44,13,26,41,41,78,78,68,57,49,49,69,43,43])) (.cover [78,68,17,89,18,62,93,13,26,73,17,68,13,73,18,93])) (.cover [31,17,21,53,12,16,28,61,92,87,27,40]) (.cover [31,87,92,90,28,27,16,61,40,12,90,92,28,16,61,12]))
    (.split 21 (.cover [19,12,30,69,25,32,36,42,71,39,14]) (.cover [78,12,13,17,18,25,32,84,53,68,73,14]) (.cover [78,68,17,89,18,62,93,36,13,26,84,73,42,17,68,13,73,14,18,83,93])) (.cover [18,12,32,39,32,84,25,36,36,25,84,42,42,72,83,14,83]))
    (.split 10
    (.split 19 (.cover [13,34,43,32,90,37,59,70,79,64,75]) (.cover [13,19,42,70,38,59,79,43,92,47,37,22]) (.cover [13,78,92,76,38,42,37,59,79,67,66,37,51,92,78,42,38,22,70,70,66,67]))
    (.split 19 (.cover [13,16,20,25,37,44,47,59,64,29,7,88,48,93]) (.cover [24,59,66,42,93,37,90,44,38,20,67,88]) (.cover [13,78,92,76,38,42,37,59,44,67,66,37,51,92,78,42,38,22,88,16,20,66,67])) (.cover [13,44,29,47,47,25,37,59,44,25,65,59,16,58,64,93,7,20,88,16,20,48,93])) (.cover [13,16,22,29,47,47,37,59,79,79,37,59,64,64,75,70,70,48]))
    (.split 6 (.cover [19,31,5,7,10,14,40,51,60,62,63,69,1,69]) (.cover [19,5,7,10,14,40,51,60,62,63,69,1,37,64]) (.cover [34,69,29,47,47,14,37,59,7,79,1,79,37,59,40,64,51,64,62,75,60,70,70,48,10])) (.cover [19,69,5,10,60,14,62,7,63,1,40,51,40,51,62,7,63,60,14,69,5,10]))
    (.split 28
    (.split 7 (.cover [53,67,8,9,11,26,27,35,48,54,57,3,58,58]) (.cover [43,35,26,58,42,37,45,11,8,36,27,9]) (.cover [30,57,32,39,32,48,3,84,25,36,36,25,84,9,27,58,42,42,26,72,83,35,14,11,83]))
    (.split 6 (.cover [31,58,60,63,5,40,10,69,51,62,14,3,1,7]) (.cover [7,8,9,11,26,27,35,37,57,64,36,51,48,10]) (.clash 48)) (.clash 0)) (.cover [36,57,35,8,11,48,3,27,58,26,54,9,27,58,26,54,9,57,35,8,0,11,48]))
    (.split 24
    (.split 28
    (.split 17 (.cover [13,18,4,6,22,29,39,46,50,55,56,65,65,2]) (.cover [4,93,29,55,46,39,6,22,56,61,28,65,2,16]) (.cover [17,87,92,90,6,29,39,28,27,16,46,61,40,65,12,90,92,2,22,28,55,16,61,12,50]))
    (.split 6 (.cover [19,14,51,40,63,69,7,60,62,10,5,1,65,2]) (.cover [4,6,7,10,14,22,37,46,55,64,13,29,40,69]) (.clash 29)) (.clash 0))
    (.split 6
    (.split 7
    (.split 17 (.cover [13,4,6,8,9,35,54,58,53,3,22,0,11,48]) (.cover [6,8,9,26,28,35,54,58,61,27,46,22,2,0,12,50]) (.clash 27)) (.cover [4,6,9,35,36,42,50,54,58,83,39,3,27,26,0,11]) (.clash 39))
    (.split 14
    (.split 18
    (.split 21 (.cover [61,4,50,22,6,46,39,29,3,58,2,54,57,35,0,48]) (.cover [6,8,9,13,18,27,93,29,39,46,26,22,2,17,35,0,48]) (.clash 26)) (.cover [13,4,6,8,9,19,29,39,58,46,27,22,64,56,0,11,48,50]) (.clash 56)) (.cover [61,8,26,31,59,57,21,29,39,37,65,46,22,54,0,48,50]) (.clash 37)) (.clash 29)) (.clash 0)) (.cover [13,6,29,39,6,29,39,4,65,46,4,65,46,56,22,2,56,22,0,55,50,0,55,50])) (.cover [1,2,3,72,74,75,76,77,81,82,85,86,87,88,89,89]) (.cover [87,82,76,2,89,75,72,3,77,88,74,1,85,81,86,87,82,76,2,89,75,72,3,77,88,74,1,85,81,86]))

set_option maxRecDepth 16384 in
private theorem certificate_ok : passes certificate (fun _ => none) = true := by decide +kernel

private theorem forced_profile (m : Label → ℕ) (hz : m 0 = 0) (ht : (∑ i, m i) = 18)
    (hc : ∀ r, lineSum m r ≤ 2) : ∀ i, m i ≤ profile i := by
  have covers : ∀ i : Label, i ≠ 0 → ∃ r : Fin 94, i = (flag r).i ∨ i = (flag r).j ∨ i = (flag r).k := by
    decide +kernel
  have hb (i : Label) : m i ≤ 2 := by
    by_cases he : i = 0
    · simp [he,hz]
    obtain ⟨r,hr⟩ := covers i he
    have hh := hc r
    unfold lineSum at hh
    rcases hr with e | e | e <;> rw [e] <;> omega
  apply passes_sound m ht hc hb certificate (fun _ => none) _ certificate_ok
  intro i
  by_cases he : i = 0 <;> simp [low,high,he,hz,hb]


private def multiplicity {ι : Type} [Fintype ι] (a : ι → Label) (f : Label) :=
  (Finset.univ.filter fun s => a s = f).card

private theorem counts {ι : Type} [Fintype ι] (a : ι → Label) (T : Finset Label) :
    (∑ f ∈ T, multiplicity a f) = (Finset.univ.filter fun s => a s ∈ T).card :=
  Finset.sum_card_fiberwise_eq_card_filter _ _ _

private theorem actual_profile {a : Fin 18 → Label} {c : Fin 18 → O}
    (hn : ∀ s, a s ≠ 0) (h : Spans a c) : multiplicity a = profile := by
  have hz : multiplicity a 0 = 0 := by simp [multiplicity, hn]
  have ht : (∑ f, multiplicity a f) = 18 := by simpa using counts a Finset.univ
  have distinct : ∀ r : Fin 94, let g := flag r
      g.i ≠ g.j ∧ g.i ≠ g.k ∧ g.j ≠ g.k := by decide +kernel
  have upper := forced_profile (multiplicity a) hz ht (by
    intro r
    let g := flag r
    let T : Finset Label := {g.i,g.j,g.k}
    have he : Finset.univ.filter (fun s => a s ∈ T) = (slots g a)ᶜ := by
      ext s
      have eq := (flags_ok r).2 (a s)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, slots,
        T, Finset.mem_insert, Finset.mem_singleton, live, Bool.not_eq_true, Bool.or_eq_false_iff]
      simpa [hn s, g, and_assoc] using eq
    obtain ⟨hij,hik,hjk⟩ := distinct r
    have hc := counts a T
    rw [he, Finset.card_compl, Fintype.card_fin] at hc
    simp [T, g, hij, hik, hjk] at hc
    have hl := chart_lower h g (flags_ok r)
    change 16 ≤ (slots (flag r) a).card at hl
    unfold lineSum
    omega)
  have ht' : (∑ f, profile f) = 18 := by decide +kernel
  exact funext fun f => (Finset.sum_eq_sum_iff_of_le (fun i _ => upper i)).mp
    (ht.trans ht'.symm) f (Finset.mem_univ _)

private def pencil (k : Fin 3) : Flag := flag ⟨k.val + 1, by omega⟩

private theorem pencil_ok (k : Fin 3) : chartOK (pencil k) := flags_ok _

private theorem saturated {a : Fin 18 → Label} (hm : multiplicity a = profile) (k : Fin 3) :
    (slots (pencil k) a).card = 16 := by
  let T := Finset.univ.filter (live (pencil k) ·)
  have h := counts a T
  simp only [hm, T, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.symm.trans ((show ∀ l : Fin 3,
    (∑ f ∈ Finset.univ.filter (live (pencil l) ·), profile f) = 16 by decide +kernel) k)

private theorem pencil_independent {a : Fin 18 → Label} {c : Fin 18 → O}
    (h : Spans a c) (hm : multiplicity a = profile) (k : Fin 3) :
    LinearIndependent K (vec (pencil k) a c) := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  apply le_antisymm
  · rw [Fintype.card_coe, saturated hm]
    exact chart_rank h _ (pencil_ok k)
  · exact finrank_range_le_card _

private def four : Fin 3 → Fin 4 → Label := ![![1,5,9,13], ![2,10,22,30], ![3,15,23,27]]

private def groupPair (g : Fin 3) : O →ₗ[K] Pair :=
  ![LinearMap.inl K O O, LinearMap.inr K O O, (LinearMap.id (R := K) (M := O)).prod LinearMap.id] g

private theorem group_chart (k g : Fin 3) (t : Fin 4) (c : O) :
    (chart (pencil k) (product (four g t) c)).1 = groupPair g (twist 9 c) := by
  have data : ∀ k : Fin 3, (pencil k).x = 1 ∧ (pencil k).y = 2 ∧ (pencil k).out = 9 := by
    decide +kernel
  obtain ⟨hx,hy,ho⟩ := data k
  change (twist _ (product _ _ _),twist _ (product _ _ _)) = _
  simp only [hx,hy,ho,product]
  have bits : ∀ (g : Fin 3) (t : Fin 4),
      dotMask (four g t).val 1 = (g != 1) ∧ dotMask (four g t).val 2 = (g != 0) := by decide +kernel
  simp only [Fin.val_one, show (2 : Label).val = 2 by rfl, (bits g t).1, (bits g t).2]
  fin_cases g <;> simp [groupPair]

private theorem four_dimension {V : Submodule K O} (v : Fin 4 → O) (hv : ∀ i, v i ∈ V)
    (hn : ∀ i, v i ≠ 0) (hi : Function.Injective v) : 3 ≤ rk V := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  let f : Option (Fin 4) → V := fun i => i.elim 0 (fun j => ⟨v j, hv j⟩)
  have hf : Function.Injective f := by
    rintro ( _ | x) ( _ | y) he
    · rfl
    · exact (hn y (congrArg Subtype.val he).symm).elim
    · exact (hn x (congrArg Subtype.val he)).elim
    · exact congrArg some (hi (congrArg Subtype.val he))
  have hc := Fintype.card_le_of_injective f hf
  rw [Module.card_eq_pow_finrank (K := K) (V := ↥V)] at hc
  simp only [Fintype.card_option, Fintype.card_fin, ZMod.card] at hc
  change 5 ≤ 2 ^ rk V at hc
  by_contra! hl
  interval_cases e : rk V <;> simp_all

private theorem groups_small {S : Set Pair} (hs : ∀ x ∈ S, simple x)
    (ho : ∀ w : Wide, ((w,0),(0,w)) ∈ span K S) (hd : rk (span K S) ≤ 8)
    (hg : ∀ g, 3 ≤ rk ((span K S).comap (groupPair g))) : False := by
  let D := span K S
  let A := firstFibre D
  let B := D.comap (groupPair 1)
  let C := D.comap (groupPair 2)
  let I := secondImage D
  have hr := total_rank hs (outer_full ho)
  have hzero : A ⊓ I = ⊥ := Submodule.finrank_eq_zero.mp (show rk (firstFibre (span K S) ⊓
    secondImage (span K S)) = 0 by omega)
  have hbi : B ⊔ C ≤ I := sup_le (fun x hx => second_mem (x := (0,x)) hx)
    (fun x hx => second_mem (x := (x,x)) hx)
  have hbc : B ⊓ C = ⊥ := by
    apply bot_unique
    intro x hx
    have hb : ((0 : O),x) ∈ D := hx.1
    have hc : (x,x) ∈ D := hx.2
    have ha : x ∈ A := by
      apply axis_mem.mpr
      simpa [Prod.mk_sub_mk] using D.sub_mem hc hb
    have he : x ∈ A ⊓ I := ⟨ha,second_mem hb⟩
    rwa [hzero] at he
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq B C
  rw [hbc, finrank_bot, add_zero] at hsum
  have he := Submodule.finrank_mono hbi
  rw [hsum] at he
  have ha : 3 ≤ rk A := hg 0
  have hb : 3 ≤ rk B := hg 1
  have hc : 3 ≤ rk C := hg 2
  have hf : rk A + rk I = rk D := fibre_rank D
  change rk B + rk C ≤ rk I at he
  change rk D ≤ 8 at hd
  omega

/-- The three field-pencil restrictions are tight. Agreement on one pencil
slice would identify two products on that restriction if the outputs agreed. -/
private theorem exclude_profile {a : Fin 18 → Label} {c : Fin 18 → O}
    (h : Spans a c) (hm : multiplicity a = profile) : False := by
  classical
  let g₀ := pencil 0
  let U := span K (Set.range (vec g₀ a c))
  let P := short '' Set.range (vec g₀ a c)
  have he : pairSet U = span K P := Submodule.map_span ..
  have hh (s t u : Wide) : (((s,0),(0,s)),(t,u)) ∈ U := chart_model h g₀ (pencil_ok 0) s t u
  have ho (s : Wide) : ((s,0),(0,s)) ∈ span K P :=
    he ▸ (show _ ∈ pairSet U from ⟨_, hh s 0 0, rfl⟩)
  have hu := finrank_range_le_card (R := K) (vec g₀ a c)
  rw [Fintype.card_coe, saturated hm 0] at hu
  have hd := extension_bound lastMap LinearMap.inr_injective (D := U)
    (by rintro _ ⟨⟨t,u⟩,rfl⟩; exact hh 0 t u) (fun _ => rfl)
  rw [he, dimO] at hd
  change rk U ≤ 16 at hu
  apply groups_small (S := P) (by
    rintro _ ⟨x,hx,rfl⟩; exact chart_simple g₀ a c x hx) ho (by omega)
  intro g
  have pos : ∀ (g : Fin 3) (i : Fin 4), 0 < profile (four g i) := by decide +kernel
  have ex (t : Fin 4) : ∃ s, a s = four g t := by
    have ht := pos g t
    rw [← hm] at ht
    obtain ⟨s,hs⟩ := Finset.card_pos.mp ht
    exact ⟨s,(Finset.mem_filter.mp hs).2⟩
  choose idx ha using ex
  have lives : ∀ (k g : Fin 3) (t : Fin 4), live (pencil k) (four g t) = true := by decide +kernel
  let atSlot (k : Fin 3) (t : Fin 4) : slots (pencil k) a :=
    ⟨idx t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ha t ▸ lives k g t)⟩⟩
  let v (t : Fin 4) := twist 9 (c (idx t))
  have ev (k : Fin 3) (t : Fin 4) : vec (pencil k) a c (atSlot k t) =
      (groupPair g (v t), if dotMask (four g t).val (pencil k).z.val then v t else 0) := by
    change chart _ (product (a (idx t)) _) = _
    rw [ha]
    apply Prod.ext (group_chart k g t _)
    change twist (pencil k).out (if dotMask _ _ then _ else _) = _
    have hout : ∀ l : Fin 3, (pencil l).out = 9 := by decide +kernel
    rw [hout]
    split <;> simp [v, atSlot]
  apply four_dimension v
  · intro t
    change groupPair g (v t) ∈ span K P
    exact subset_span ⟨_, ⟨atSlot 0 t,rfl⟩, congrArg Prod.fst (ev 0 t)⟩
  · intro t ht
    apply (pencil_independent h hm 0).ne_zero (atSlot 0 t)
    rw [ev,ht]; simp
  · intro i j hij
    have agree : ∀ (g : Fin 3) (i j : Fin 4), ∃ k : Fin 3,
        dotMask (four g i).val (pencil k).z.val = dotMask (four g j).val (pencil k).z.val := by
      decide +kernel
    obtain ⟨k,hk⟩ := agree g i j
    have eq := (pencil_independent h hm k).injective (show
      vec (pencil k) a c (atSlot k i) = vec (pencil k) a c (atSlot k j) by rw [ev,ev,hij,hk])
    have keys : four g i = four g j :=
      (ha i).symm.trans ((congrArg (fun s : slots (pencil k) a => a s.val) eq).trans (ha j))
    exact (show ∀ g : Fin 3, ∀ i j : Fin 4, four g i = four g j → i = j by decide +kernel) g i j keys

/-- The rank-two-normal binary two-row hyperplane needs at least nineteen
products. Right factors are arbitrary, so the bound applies with distinct pure widths. -/
theorem rank_ge_nineteen {n : ℕ} (a : Fin n → Label) (c : Fin n → O) (h : Spans a c) : 19 ≤ n := by
  by_contra! hs
  let a' (i : Fin 18) := if hi : i.val < n then
    if a ⟨i.val,hi⟩ = 0 then (1 : Label) else a ⟨i.val,hi⟩ else 1
  let c' (i : Fin 18) := if hi : i.val < n then c ⟨i.val,hi⟩ else 0
  have hn : ∀ i, a' i ≠ 0 := by
    intro i
    by_cases hi : i.val < n
    · by_cases hz : a ⟨i.val,hi⟩ = 0 <;> simp [a',hi,hz]
    · simp [a',hi]
  have hspan : span K (Set.range (fun s => product (a s) (c s))) ≤
      span K (Set.range (fun s => product (a' s) (c' s))) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hz : a i = 0
    · have zero : product (a i) (c i) = 0 := by simp [hz, product, dotMask, funext_iff]
      change product (a i) (c i) ∈ _
      rw [zero]; exact zero_mem _
    · let j : Fin 18 := ⟨i.val, by have := i.isLt; omega⟩
      exact subset_span ⟨j, by simp [a',c',j,i.isLt,hz]⟩
  have hh : Spans a' c' := fun y w => hspan (h y w)
  exact exclude_profile hh (actual_profile hn hh)


/-- In the two surviving rows the defining equation has normal with pivots
at (0,1) and (1,2). The third row vanishes. -/
def hyperplane : Submodule K Square where
  carrier := {X | X 2 = 0 ∧ X 0 1 = X 1 2}
  zero_mem' := ⟨rfl,rfl⟩
  add_mem' := by rintro X Y ⟨hX,hx⟩ ⟨hY,hy⟩; exact ⟨by simp [hX,hY],by simp [hx,hy]⟩
  smul_mem' := by rintro t X ⟨hX,hx⟩; exact ⟨by simp [hX],by simp [hx]⟩

private def leftInput (x : Label) : Square :=
  ![![bit x.val 0,bit x.val 3,bit x.val 2], ![bit x.val 1, if dotMask x.val 28 then 1 else 0,
    bit x.val 3],0]

private theorem left_mem (x : Label) : leftInput x ∈ hyperplane := ⟨rfl,rfl⟩

private def labelOf (b : Fin 2 → Vec) : Label := Fin.ofNat 32
  ((b 0 0).val + 2*(b 1 0).val + 4*(b 0 2 + b 1 1).val +
    8*(b 0 1 + b 1 1 + b 1 2).val + 16*(b 1 1).val)

private theorem read_left (A : Square) (x : Label) :
    squarePair A (leftInput x) = if dotMask (labelOf ![A 0,A 1]).val x.val then 1 else 0 := by
  have h : ∀ (b : Fin 2 → Vec) (x : Label),
      dotProduct (b 0) (leftInput x 0) + dotProduct (b 1) (leftInput x 1) =
        if dotMask (labelOf b).val x.val then 1 else 0 := by decide +kernel
  convert h ![A 0,A 1] x using 1
  change (∑ r, dotProduct (A r) (leftInput x r)) = _
  rw [Fin.sum_univ_three]
  simp [leftInput]

private def outputUnit (r : Fin 2) (k : Fin 4) : Rect := fun j l =>
  if j = r.castSucc then if l = k then 1 else 0 else 0
private def rightInput (v : Column) (w : Wide) : Rect := fun j k => bit v.val j.val * w k

private theorem tensor_unit (X : Square) (Y : Rect) (r : Fin 2) (k : Fin 4) :
    tensor X Y (outputUnit r k) = ∑ j, X r.castSucc j * Y j k := by
  simp [tensor, outputUnit, mul_ite, Finset.sum_ite_irrel]

private theorem column_eq (x : Label) (y : Column) (w : Wide) (r : Fin 2) (k : Fin 4) :
    tensor (leftInput x) (rightInput y w) (outputUnit r k) = bit (columnValue x y).val r.val * w k := by
  have h : ∀ (x : Label) (y : Column) (r : Fin 2),
      (∑ j : Fin 3, leftInput x r.castSucc j * bit y.val j.val) = bit (columnValue x y).val r.val := by
    decide +kernel
  rw [tensor_unit, ← h, Finset.sum_mul]
  simp only [rightInput, mul_assoc]

private def readOutput (r : Fin 2) (k : Fin 4) : O →ₗ[K] K :=
  (LinearMap.proj k).comp (![LinearMap.fst K Wide Wide, LinearMap.snd K Wide Wide] r)

private def outCoeff (C : Code) (s : Fin 27) : O :=
  (fun k => C (outputUnit 0 k) s, fun k => C (outputUnit 1 k) s)

private theorem out_eq (C : Code) (s : Fin 27) (r : Fin 2) (k : Fin 4) :
    readOutput r k (outCoeff C s) = C (outputUnit r k) s := by fin_cases r <;> rfl

private theorem read_paint (r : Fin 2) (k : Fin 4) (v : Fin 4) (w : Wide) :
    readOutput r k (paint v w) = bit v.val r.val * w k := by fin_cases r <;> rfl

/-- The ID29 branch in the project's `Minor` convention, for any set of
surviving slots and arbitrary right and output codes. -/
theorem minor_ge_nineteen {A : Labels} {B C : Code} {J : Slots}
    (h : Minor A B C J hyperplane ⊤) : 19 ≤ J.card := by
  let e : Fin J.card ≃ J := (J.orderIsoOfFin rfl).toEquiv
  let a (i : Fin J.card) := labelOf ![A (e i) 0,A (e i) 1]
  let c (i : Fin J.card) := outCoeff C (e i)
  apply rank_ge_nineteen a c
  intro y w
  let Y := rightInput y w
  let b (i : Fin J.card) := B Y (e i)
  let L := ∑ i, b i • product (a i) (c i)
  have coeff (x : Label) (r : Fin 2) (k : Fin 4) :
      readOutput r k (L x) = readOutput r k (paint (columnValue x y) w) := by
    let Z := outputUnit r k
    let v (s : Fin 27) := squarePair (A s) (leftInput x) * B Y s * C Z s
    have eq : (∑ i, v (e i)) = tensor (leftInput x) Y Z := by
      rw [e.sum_comp (fun s : J => v s), Finset.sum_coe_sort]
      exact h _ (left_mem x) Y Submodule.mem_top Z
    rw [read_paint, ← column_eq, ← eq]
    simp only [L, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    change b i * readOutput r k (product (a i) (c i) x) =
      squarePair (A (e i)) (leftInput x) * b i * C Z (e i)
    rw [read_left]
    change _ = (if dotMask (a i).val x.val then _ else _) * _ * _
    unfold product
    split <;> simp [c,out_eq,Z]
  have eq : L = fun x => paint (columnValue x y) w := by
    funext x
    exact Prod.ext (funext (coeff x 0)) (funext (coeff x 1))
  rw [← eq]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i,rfl⟩))


def rectNormal : RowBox := !![0,1,0; 0,0,1]

private def takeRows : Rect →ₗ[K] RowOutput where
  toFun Z r := Z r.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem rowMinor_flag {A : RowLabels} {B : Code} {C : RowOutput →ₗ[K] Word} {J : Slots}
    (hm : RowMinor A B C J (rowHyperplane rectNormal)) : 19 ≤ J.card := by
  let A' : Labels := fun s => ![A s 0,A s 1,0]
  apply minor_ge_nineteen (A := A') (B := B) (C := C.comp takeRows)
  intro X hX Y _ Z
  have hx : X 0 1 = X 1 2 := hX.2
  have hz : X 2 = 0 := hX.1
  let x : RowBox := fun r => X r.castSucc
  have hx' : x ∈ rowHyperplane rectNormal := by
    change (∑ r, ∑ t, rectNormal r t * x r t) = 0
    simp [rectNormal,x,Fin.sum_univ_two,Fin.sum_univ_three,hx,CharTwo.add_self_eq_zero]
  have hp (s : Fin 27) : squarePair (A' s) X = rowPair (A s) x := by
    simp [squarePair,rowPair,A',x,Fin.sum_univ_three,Fin.sum_univ_two]
  have he : tensor X Y Z = rowTensor x Y (takeRows Z) := by
    simp [tensor,rowTensor,x,takeRows,Fin.sum_univ_three,Fin.sum_univ_two,hz]
  simpa only [hp,he,LinearMap.comp_apply] using hm x hx' Y (takeRows Z)

private def cycleInner : RowChange 3 :=
  ⟨!![0,1,0; 0,0,1; 1,0,0], !![0,0,1; 1,0,0; 0,1,0],
    by decide +kernel, by decide +kernel⟩

private theorem rank_two_orbit {N : RowBox} (hN : 2 ≤ (Matrix.of N).rank) :
    ∃ (L : RowChange 2) (P : RowChange 3),
      Matrix.of N = L.val * Matrix.of rowRankTwoNormal * P.valᵀ := by
  have hn : N ≠ 0 := by rintro rfl; simp at hN
  obtain ⟨L,P,h₁ | h₂⟩ := row_normal_orbit hn
  · have hr := (Matrix.rank_mul_le_left (L.val * Matrix.of rowRankOneNormal) P.valᵀ).trans
        (Matrix.rank_mul_le_right L.val (Matrix.of rowRankOneNormal))
    rw [← h₁] at hr
    have hlow : (Matrix.of rowRankOneNormal).rank ≤ 1 := by
      change (Matrix.single 1 2 (1 : K) : Matrix (Fin 2) (Fin 3) K).rank ≤ 1
      rw [Matrix.single_eq_single_vecMulVec_single]
      exact Matrix.rank_vecMulVec_le _ _
    omega
  · exact ⟨L,P,h₂⟩

private theorem cycle_normal : Matrix.of rowRankTwoNormal =
    (1 : RowChange 2).val * Matrix.of rectNormal * cycleInner.valᵀ := by decide +kernel

/-- Unmarked lower bound for every rank-two normal on a two-row left input. -/
theorem rowMinor_ge_nineteen {N : RowBox} (hN : 2 ≤ (Matrix.of N).rank)
    {A : RowLabels} {B : Code} {C : RowOutput →ₗ[K] Word} {J : Slots}
    (hm : RowMinor A B C J (rowHyperplane N)) : 19 ≤ J.card := by
  obtain ⟨L,P,he⟩ := rank_two_orbit hN
  exact rowMinor_flag (rowMinor_change 1 cycleInner cycle_normal (rowMinor_change L P he hm))

/-- The marked statement in the canonical interface used by the row-cut reduction. -/
theorem marked_rank_two : RowPointAt rowRankTwoNormal := by
  intro A B C J _ hm
  exact rowMinor_flag (rowMinor_change 1 cycleInner cycle_normal hm)


/-! ## A marked formula of length nineteen

The seed consists of the width-three ID29 formula and a five-product width-one
formula. Binary flips on pairs sharing a factor give the coefficients below.
The proof checks these coefficients directly. In each triple the right bit
`3k+j` refers to input entry `Y j k`, and output bit `2k+r` refers to row `r`
at width `k`. The first mask uses the five flag coordinates above.
-/

/-- Left, right and trace-ordered output masks of a marked optimal formula. -/
def upperTerms : Array (ℕ × ℕ × ℕ) := #[
  (27,2089,64), (22,129,31), (8,3718,15), (13,265,44), (8,310,195),
  (15,9,40), (12,4,1), (30,640,63), (20,1554,2), (1,321,16),
  (2,201,32), (12,41,68), (5,256,60), (20,1553,130), (23,2601,85),
  (20,17,136), (23,2600,21), (30,512,255), (8,3894,207)]

private def used : Slots := Finset.univ.filter fun s : Fin 27 => s.val < 19

/-- The unused slots get a rank-two right factor because the ambient width
condition tests all 27 slots. Their left and output factors vanish. -/
private def term (s : Fin 27) : ℕ × ℕ × ℕ :=
  if s.val < 19 then upperTerms[s.val]! else (0,17,0)

private def upperA (s : Fin 27) : RowBox :=
  let f := (term s).1
  ![![bit f 0, bit f 3 + bit f 4, bit f 2 + bit f 4],
    ![bit f 1, bit f 4, 0]]

private def upperB (s : Fin 27) : Rect := fun j k => bit (term s).2.1 (3*k.val+j.val)
private def upperC (s : Fin 27) : RowOutput := fun r k => bit (term s).2.2 (2*k.val+r.val)

private def outputCode : RowOutput →ₗ[K] Word where
  toFun Z s := ∑ r, ∑ k, upperC s r k * Z r k
  map_add' Z T := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' d Z := by
    ext s
    change (∑ r, ∑ k, upperC s r k * (d * Z r k)) = d * ∑ r, ∑ k, upperC s r k * Z r k
    simp only [Finset.mul_sum, mul_left_comm]

private def smallInput (x : Label) : RowBox := fun r => leftInput x r.castSucc

private theorem small_inputs : ∀ X : RowBox, X ∈ rowHyperplane rectNormal →
    ∃ x : Label, X = smallInput x := by
  change ∀ X : RowBox, rowPair rectNormal X = 0 → ∃ x, X = smallInput x
  decide +kernel

private theorem upper_pair : ∀ (s : Fin 27) (x : Label),
    rowPair (upperA s) (smallInput x) = if dotMask (term s).1 x.val then 1 else 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem upper_coefficients : ∀ (x : Label) (r : Fin 2) (l : Fin 4) (j : Fin 3) (k : Fin 4),
    (∑ s ∈ used, ((if dotMask (term s).1 x.val then (1 : K) else 0) * upperC s r l) *
      upperB s j k) = if k = l then smallInput x r j else 0 := by decide +kernel

private theorem collect {ρ κ : Type} [Fintype ρ] [Fintype κ] (h : Fin 27 → K)
    (M : Fin 27 → ρ → κ → K) (Z : ρ → κ → K) :
    (∑ s ∈ used, h s * ∑ r, ∑ k, M s r k * Z r k) =
      ∑ r, ∑ k, (∑ s ∈ used, h s * M s r k) * Z r k := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (s := used)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem upper_minor : RowMinor upperA (rectCode upperB) outputCode used (rowHyperplane rectNormal) := by
  intro X hX Y Z
  obtain ⟨x,rfl⟩ := small_inputs X hX
  let d (s : Fin 27) : K := rowPair (upperA s) (smallInput x)
  have row (r : Fin 2) (l : Fin 4) :
      (∑ s ∈ used, d s * rectCode upperB Y s * upperC s r l) = ∑ j, smallInput x r j * Y j l := by
    calc
      _ = ∑ s ∈ used, (d s * upperC s r l) * ∑ j, ∑ k, upperB s j k * Y j k :=
        Finset.sum_congr rfl (fun _ _ => mul_right_comm ..)
      _ = _ := by
        rw [collect]
        simp only [d, upper_pair]
        simp_rw [upper_coefficients x r l]
        simp [ite_mul]
  change (∑ s ∈ used, (d s * rectCode upperB Y s) * ∑ r, ∑ l, upperC s r l * Z r l) = _
  rw [collect]
  simp_rw [row, Finset.sum_mul]
  unfold rowTensor
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private def wide (v : Fin 16) : Wide := fun k => bit v.val k.val
private def widthRow (s : Fin 27) (j : Fin 3) : ℕ :=
  (List.range 4).foldl (fun m k => if (term s).2.1.testBit (3*k+j.val) then m + 2^k else m) 0
private def inWidth (s : Fin 27) (v : Fin 16) : Bool :=
  decide (∀ j : Fin 3, widthRow s j = 0 ∨ widthRow s j = v.val)

private theorem marked_upper : lineOne (rectCode upperB) := by
  intro v hv I hI
  have enc : ∀ v : Wide, ∃ m : Fin 16, v = wide m := by decide +kernel
  obtain ⟨m,rfl⟩ := enc v
  have hm : m ≠ 0 := by rintro rfl; exact hv (by decide +kernel)
  have census : ∀ m : Fin 16, m ≠ 0 → (Finset.univ.filter (inWidth · m)).card =
      if m ∈ ([1,3,4,8,10] : List (Fin 16)) then 1 else 0 := by decide +kernel
  have cap : (Finset.univ.filter (inWidth · m)).card ≤ 1 := by rw [census m hm]; split <;> decide
  apply (Finset.card_le_card ?_).trans cap
  intro s hs
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  by_contra hbad
  have sep : ∀ (m : Fin 16) (s : Fin 27), m ≠ 0 → inWidth s m ≠ true →
      ∃ (j : Fin 3) (l : Fin 16), dotProduct (wide l) (wide m) = 0 ∧
        dotProduct (upperB s j) (wide l) = 1 := by decide +kernel
  obtain ⟨j,l,ho,hit⟩ := sep m s hm hbad
  let Y : Rect := fun i => if i = j then wide l else 0
  have hc : Y ∈ colCut (wide m) := by
    apply (mem_widthPlane _ _ _).mpr
    intro i
    by_cases e : i = j <;> simp [Y,e,ho]
  have he := hI hc s (Finset.notMem_compl.mpr hs)
  change (∑ i, dotProduct (upperB s i) (Y i)) = 0 at he
  have ep : (∑ i, dotProduct (upperB s i) (Y i)) = dotProduct (upperB s j) (wide l) := by
    rw [Finset.sum_eq_single j]
    · simp [Y]
    · intro i _ h; simp [Y,h]
    · simp
  exact one_ne_zero (hit.symm.trans (ep.symm.trans he))

/-- A formula in the marked project convention, with exactly `n` surviving slots. -/
def HasMarkedFormula (N : RowBox) (n : ℕ) : Prop :=
  ∃ (A : RowLabels) (B : Code) (C : RowOutput →ₗ[K] Word) (J : Slots),
    J.card = n ∧ lineOne B ∧ RowMinor A B C J (rowHyperplane N)

/-- A 19-slot witness for the flag representative. -/
theorem marked_upper_nineteen : HasMarkedFormula rectNormal 19 :=
  ⟨upperA, rectCode upperB, outputCode, used, by decide +kernel, marked_upper, upper_minor⟩

private theorem carry_formula {a c : RowBox} (L : RowChange 2) (P : RowChange 3)
    (e : Matrix.of a = L.val * Matrix.of c * P.valᵀ) {n : ℕ} :
    HasMarkedFormula c n → HasMarkedFormula a n := by
  rintro ⟨A,B,C,J,hJ,hB,hm⟩
  have undo : Matrix.of c = (L⁻¹).val * Matrix.of a * (P⁻¹).valᵀ := by
    rw [e, Matrix.mul_assoc L.val, ← Matrix.mul_assoc (L⁻¹).val, Units.inv_mul,
      Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, Units.inv_mul,
      Matrix.transpose_one, Matrix.mul_one]
  exact ⟨_,_,_,J,hJ,lineOne_inner hB P⁻¹,rowMinor_change L⁻¹ P⁻¹ undo hm⟩

/-- Nineteen is the exact marked length for every rank-two normal. -/
theorem marked_rank_exact {N : RowBox} (hN : 2 ≤ (Matrix.of N).rank) :
    HasMarkedFormula N 19 ∧ ∀ n, HasMarkedFormula N n → 19 ≤ n := by
  obtain ⟨L,P,he⟩ := rank_two_orbit hN
  refine ⟨carry_formula L P he (carry_formula 1 cycleInner cycle_normal marked_upper_nineteen), ?_⟩
  rintro _ ⟨A,B,C,J,rfl,_,hm⟩
  exact rowMinor_ge_nineteen hN hm

end Lower28.MarkedRankTwo
