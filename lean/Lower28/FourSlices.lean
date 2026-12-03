module
public import Lower28.Basic

/-! The last length-eighteen profile on the rank-two hyperplane.
The common inner coordinate has three output directions. In the span
of the left-output products, the sum of their image dimensions is at
most twice the dimension of their joint image. The fourth and fifth
coordinates bound that joint dimension by eight. In each direction
we also obtain an image dimension of at least six. -/

@[expose] public section
namespace Lower28.FourSlices

open Submodule Module
abbrev O := Wide × Wide
abbrev Triple := Fin 3 → O
abbrev Data := Triple × Triple

def axis (i : Fin 3) (w : Wide) : O := ![(w, 0), (0, w), (w, w)] i

def left (s : Wide) : Triple := fun i => axis i s
def right (t u : Wide) : Triple := ![(u, 0), (0, t), (t + u, t + u)]
def target (s t u : Wide) : Data := (left s, right t u)

def q : Fin 3 → Fin 3 := ![1, 0, 1]
def r : Fin 3 → Fin 3 := ![2, 2, 0]

variable {ι : Type} [Fintype ι]

/-- The first three bits are evaluations at 1, 2, 3. The last three
are at 20, 16, 28, in the order of their output directions. -/
def dyad (b d : Fin 3 → Bool) (c : O) : Data :=
  (fun i => if b i then c else 0, fun i => if d i then c else 0)

def live (b d : Fin 3 → Bool) := b 0 || b 1 || b 2 || d 0 || d 1
def rest (b d : Fin 3 → Bool) (i : Fin 3) := !b i && (b (q i) || d (q i) || d (r i))

private theorem dimO : finrank K O = 8 := by simp [O, finrank_prod, Wide]
private theorem dimTriple : finrank K Triple = 24 := by
  rw [finrank_pi_fintype]
  simp

private theorem sum_le {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U W : Submodule K V) : finrank K ↥(U ⊔ W) ≤ finrank K U + finrank K W := by
  have := finrank_sup_add_finrank_inf_eq U W
  omega

omit [Fintype ι] in
private theorem few {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (g : ι → V) (I : Finset ι) (U : Submodule K V) (h : ∀ j ∉ I, g j ∈ U) :
    finrank K ↥(span K (Set.range g) ⊔ U) ≤ I.card + finrank K U := by
  let T := span K (Set.range (fun j : I => g j.val))
  have he : span K (Set.range g) ⊔ U ≤ T ⊔ U := by
    refine sup_le (span_le.mpr ?_) le_sup_right
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ I
    · exact mem_sup_left (subset_span ⟨⟨j, hj⟩, rfl⟩)
    · exact mem_sup_right (h j hj)
  have ht : finrank K T ≤ I.card := by
    simpa using finrank_range_le_card (R := K) (fun j : I => g j.val)
  exact (finrank_mono he).trans ((sum_le T U).trans (Nat.add_le_add_right ht _))

private def five : Data →ₗ[K] Triple × O × O where
  toFun f := (f.1, f.2 0, f.2 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def project : Data →ₗ[K] Triple := LinearMap.fst K _ _

private theorem joint_le (b d : ι → Fin 3 → Bool) (c : ι → O)
    (h16 : (Finset.univ.filter fun j => live (b j) (d j)).card ≤ 16)
    (hs : ∀ s t u, target s t u ∈ span K (Set.range fun j => dyad (b j) (d j) (c j))) :
    finrank K ↥((span K (Set.range fun j => dyad (b j) (d j) (c j))).map project) ≤ 8 := by
  let f j := dyad (b j) (d j) (c j)
  let S := span K (Set.range f)
  let D := S.map five
  let I := Finset.univ.filter fun j => live (b j) (d j)
  have hd : finrank K D ≤ 16 := by
    have h := few (five ∘ f) I ⊥ (by
      intro j hj
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true,
        live, Bool.or_eq_false_iff] at hj
      obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := hj
      have he : (f j).1 = 0 := by
        funext k
        fin_cases k <;> simp [f, dyad, h₀, h₁, h₂]
      change ((f j).1, (f j).2 0, (f j).2 1) = (0 : Triple × O × O)
      rw [he]
      simp [f, dyad, h₃, h₄])
    rw [sup_bot_eq, finrank_bot, add_zero] at h
    have he : D = span K (Set.range (five ∘ f)) := by
      unfold D S
      rw [Submodule.map_span, Set.range_comp]
    exact he.symm ▸ (h.trans h16)
  let p := LinearMap.fst K Triple (O × O)
  let g := p.domRestrict D
  let lift : (Wide × Wide) →ₗ[K] (Triple × O × O) :=
    { toFun := fun z => (0, (z.1,0), (0,z.2))
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have hin (z : Wide × Wide) : lift z ∈ D := by
    refine ⟨_, hs 0 z.2 z.1, ?_⟩
    have hz : left 0 = 0 := by funext k; fin_cases k <;> rfl
    change (left 0, (z.1, 0), (0, z.2)) = _
    rw [hz]
    rfl
  let t := lift.codRestrict D hin
  have hti : Function.Injective t := by
    intro x y he
    have hz : lift x = lift y := congrArg Subtype.val he
    exact Prod.ext (congrArg (fun z => z.2.1.1) hz) (congrArg (fun z => z.2.2.2) hz)
  have hker : LinearMap.range t ≤ LinearMap.ker g := by
    rintro _ ⟨_, rfl⟩
    rfl
  have hk := finrank_mono hker
  rw [LinearMap.finrank_range_of_inj hti, dimO] at hk
  have hr := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, show D.map p = S.map project from (Submodule.map_comp five p S).symm] at hr
  change finrank K ↥(S.map project) ≤ 8
  omega

private def atSlot (i : Fin 3) : Triple →ₗ[K] O := LinearMap.proj i

omit [Fintype ι] in
/-- Each generator misses at least one of the three binary directions. -/
private theorem dim_sum (F : ι → Triple)
    (h : ∀ j, F j 0 = 0 ∨ F j 1 = 0 ∨ F j 2 = 0) :
    let D := span K (Set.range F)
    finrank K ↥(D.map (atSlot 0)) + finrank K ↥(D.map (atSlot 1)) +
      finrank K ↥(D.map (atSlot 2)) ≤ 2 * finrank K D := by
  let D := span K (Set.range F)
  let g (i : Fin 3) := (atSlot i).domRestrict D
  let N (i : Fin 3) := LinearMap.ker (g i)
  let T := N 0 ⊔ N 1 ⊔ N 2
  have ht : T = ⊤ := by
    have hc : D ≤ T.map D.subtype := by
      apply span_le.mpr
      rintro _ ⟨j, rfl⟩
      let v : D := ⟨F j, subset_span ⟨j,rfl⟩⟩
      refine ⟨v, ?_, rfl⟩
      rcases h j with h₀|h₁|h₂
      · exact mem_sup_left (mem_sup_left (show v ∈ N 0 from h₀))
      · exact mem_sup_left (mem_sup_right (show v ∈ N 1 from h₁))
      · exact mem_sup_right (show v ∈ N 2 from h₂)
    apply top_unique
    intro x _
    obtain ⟨y, hy, he⟩ := hc x.property
    exact (Subtype.ext he : y = x) ▸ hy
  have lo := (sum_le (N 0 ⊔ N 1) (N 2)).trans (Nat.add_le_add_right (sum_le (N 0) (N 1)) _)
  change finrank K T ≤ _ at lo
  rw [ht, finrank_top] at lo
  have hh (i : Fin 3) : finrank K ↥(D.map (atSlot i)) + finrank K (N i) = finrank K D := by
    have hdim := (g i).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict] at hdim
    exact hdim
  have h₀ := hh 0
  have h₁ := hh 1
  have h₂ := hh 2
  change finrank K ↥(D.map (atSlot 0)) + finrank K ↥(D.map (atSlot 1)) +
    finrank K ↥(D.map (atSlot 2)) ≤ 2 * finrank K D
  omega

private theorem complete_axes {i j : Fin 3} (h : i ≠ j) (v : O) :
    ∃ a b, v = axis i a + axis j b := by
  obtain ⟨x,y⟩ := v
  fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
  · exact ⟨x, y, by simp [axis]⟩
  · exact ⟨x-y, y, by simp [axis]⟩
  · exact ⟨y, x, by simp [axis]⟩
  · exact ⟨y-x, x, by simp [axis]⟩
  · exact ⟨y, x-y, by simp [axis]⟩
  · exact ⟨x, y-x, by simp [axis]⟩

private theorem choose_right (i : Fin 3) (x y : Wide) :
    ∃ t u, right t u (q i) = axis (q i) x ∧ right t u (r i) = axis (r i) y := by
  fin_cases i
  · exact ⟨x, y-x, by simp [axis, q, r, right]⟩
  · exact ⟨y-x, x, by simp [axis, q, r, right]⟩
  · exact ⟨x, y, by simp [axis, q, r, right]⟩

private def three (i : Fin 3) : Data →ₗ[K] Triple where
  toFun f := ![f.1 (q i), f.2 (q i), f.2 (r i)]
  map_add' _ _ := by funext k; fin_cases k <;> rfl
  map_smul' _ _ := by funext k; fin_cases k <;> rfl

private theorem one_le (b d : ι → Fin 3 → Bool) (c : ι → O)
    (hs : ∀ s t u, target s t u ∈ span K (Set.range fun j => dyad (b j) (d j) (c j)))
    (i : Fin 3) (h8 : (Finset.univ.filter fun j => rest (b j) (d j) i).card ≤ 8) :
    6 ≤ finrank K ↥((span K (Set.range fun j => (dyad (b j) (d j) (c j)).1)).map (atSlot i)) := by
  let f j := dyad (b j) (d j) (c j)
  let D := span K (Set.range fun j => (f j).1)
  let W := D.map (atSlot i)
  have hw (w : Wide) : axis i w ∈ W := by
    have he : (span K (Set.range f)).map project = D := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    refine ⟨left w, ?_, rfl⟩
    rw [← he]
    exact ⟨_,hs w 0 0,rfl⟩
  let embed := W.subtype.compLeft (Fin 3)
  let T := LinearMap.range embed
  have memT (v : Triple) (hv : ∀ j, v j ∈ W) : v ∈ T :=
    ⟨fun j => ⟨v j, hv j⟩, rfl⟩
  let I := Finset.univ.filter fun j => rest (b j) (d j) i
  have hcard := few (three i ∘ f) I T (by
    intro j hj
    apply memT
    by_cases hb : b j i = true
    · have hmem : c j ∈ W := by
        refine ⟨(f j).1, subset_span ⟨j,rfl⟩, ?_⟩
        change (if b j i then c j else 0) = _
        rw [if_pos hb]
      have hline (x : Bool) : (if x then c j else 0) ∈ W := by split <;> simp [hmem]
      intro k
      fin_cases k <;> exact hline _
    · have hj' : rest (b j) (d j) i = false := by simpa [I] using hj
      have hq : (b j (q i) = false ∧ d j (q i) = false) ∧ d j (r i) = false := by
        simpa [rest, hb] using hj'
      intro k
      fin_cases k <;> simp [three, f, dyad, hq.1.1, hq.1.2, hq.2])
  have htop : span K (Set.range (three i ∘ f)) ⊔ T = ⊤ := by
    apply top_unique
    intro z _
    have hq : i ≠ q i := by fin_cases i <;> decide
    have hr : i ≠ r i := by fin_cases i <;> decide
    obtain ⟨a, s, h₀⟩ := complete_axes hq (z 0)
    obtain ⟨e, x, h₁⟩ := complete_axes hq (z 1)
    obtain ⟨l, y, h₂⟩ := complete_axes hr (z 2)
    obtain ⟨t,u,ht,hu⟩ := choose_right i x y
    let g := three i (target s t u)
    have hg : g ∈ span K (Set.range (three i ∘ f)) := by
      rw [Set.range_comp, ← Submodule.map_span]
      exact ⟨_,hs s t u,rfl⟩
    let v : Triple := ![axis i a, axis i e, axis i l]
    have hv : v ∈ T := by
      apply memT
      intro k
      fin_cases k <;> exact hw _
    have he : z = v + g := by
      funext k
      fin_cases k
      · exact h₀
      · exact h₁.trans (congrArg (axis i e + ·) ht.symm)
      · exact h₂.trans (congrArg (axis i l + ·) hu.symm)
    rw [he]
    exact Submodule.add_mem _ (mem_sup_right hv) (mem_sup_left hg)
  rw [htop, finrank_top, dimTriple] at hcard
  have ht : finrank K T ≤ 3 * finrank K W := by
    have := LinearMap.finrank_range_le embed
    rw [finrank_pi_fintype] at this
    simpa using this
  change I.card ≤ 8 at h8
  have h24 : 24 ≤ 8 + 3 * finrank K W := hcard.trans (Nat.add_le_add h8 ht)
  change 6 ≤ finrank K W
  omega

/-- Two independent inner coordinates use eight dimensions after deleting
the common coordinate. Every single direction needs at least six dimensions
on that coordinate, violating the binary sum bound. -/
theorem exclude (b d : ι → Fin 3 → Bool) (c : ι → O)
    (miss : ∀ j, b j 0 = false ∨ b j 1 = false ∨ b j 2 = false)
    (h16 : (Finset.univ.filter fun j => live (b j) (d j)).card ≤ 16)
    (h8 : ∀ i, (Finset.univ.filter fun j => rest (b j) (d j) i).card ≤ 8)
    (hs : ∀ s t u, target s t u ∈ span K (Set.range fun j => dyad (b j) (d j) (c j))) :
    False := by
  let f j := dyad (b j) (d j) (c j)
  let F j := (f j).1
  have hr : finrank K ↥(span K (Set.range F)) ≤ 8 := by
    have h := joint_le b d c h16 hs
    rw [Submodule.map_span, ← Set.range_comp] at h
    exact h
  have hl := dim_sum F (by
    intro j
    rcases miss j with h|h|h <;> simp [F, f, dyad, h])
  have h₀ := one_le b d c hs 0 (h8 0)
  have h₁ := one_le b d c hs 1 (h8 1)
  have h₂ := one_le b d c hs 2 (h8 2)
  dsimp only [F,f] at hr hl
  omega

end Lower28.FourSlices
