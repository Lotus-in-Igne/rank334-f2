module
public import Lower28.SixTests

@[expose] public section
namespace Lower28.SixSpaces

/-- The selected probes use one width for five representatives, and two for
representative four. Each representative has one more probe than widths. -/
def n (c : Fin 6) : ℕ := if c = 4 then 2 else 1
def probe (c : Fin 6) (k : Fin (n c + 1)) : Fin 13 :=
  if h : k.val < 2 then ⟨2*c.val + k.val, by omega⟩ else 12
def line (c : Fin 6) (j : Fin (n c)) : Wide :=
  width (widths c ⟨j.val, by have := j.isLt; unfold n at *; split at * <;> omega⟩)

def sample (c : Fin 6) : Product →ₗ[K] (Fin (n c + 1) → K) where
  toFun f k := f (X (probe c k) 0) (Y (probe c k) 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem chart_probe : ∀ (c : Fin 6) (k : Fin (n c + 1)), chart (probe c k) = c := by
  decide +kernel

private theorem line_ne : ∀ (c : Fin 6) (j : Fin (n c)), line c j ≠ 0 := by
  decide +kernel

private theorem line_test : ∀ (c : Fin 6) (k : Fin (n c + 1)) (z : K),
    ∃ j : Fin (n c), ∀ r,
      inputB (alt (probe c k) z) r = 0 ∨ inputB (alt (probe c k) z) r = line c j := by
  decide +kernel

private theorem isolates : ∀ (c : Fin 6) (k : Fin (n c + 1)),
    ∃ j : Fin 20, ∀ l : Fin (n c + 1),
      bit (signatures (probe c l)) j.val = (Pi.single (M := fun _ : Fin (n c + 1) => K) k 1) l := by
  decide +kernel

private theorem full_image (c : Fin 6) : (space c).map (sample c) = ⊤ := by
  have unit_mem (k : Fin (n c + 1)) : Pi.single k (1 : K) ∈ (space c).map (sample c) := by
    obtain ⟨j, hj⟩ := isolates c k
    refine ⟨generator c j, Submodule.subset_span ⟨j, rfl⟩, ?_⟩
    funext l
    have he := matches_generators (probe c l) 0 (Or.inr (by decide)) j
    rw [chart_probe, hj] at he
    exact he
  apply top_unique
  intro f _
  have hf : f = ∑ i, f i • Pi.single i (1 : K) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hf]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (unit_mem k)

noncomputable def pureSites (B : Code) (v : Wide) : Slots := by
  classical
  exact Finset.univ.filter fun i => ∀ y ∈ colCut v, B y i = 0

theorem line_card {B : Code} (hb : lineOne B) {v : Wide} (hv : v ≠ 0) :
    (pureSites B v).card ≤ 1 := by
  classical
  apply hb v hv
  intro y hy i hi
  exact (Finset.mem_filter.mp (Finset.notMem_compl.mp hi)).2 y hy

noncomputable def sites (c : Fin 6) (B : Code) : Slots :=
  Finset.univ.biUnion (fun j => pureSites B (line c j))

theorem sites_card (c : Fin 6) {B : Code} (hb : lineOne B) : (sites c B).card ≤ n c := by
  refine Finset.card_biUnion_le.trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => line_card hb (line_ne c j)))

def dyad (A : Fin 27 → Left → K) (B : Code) (i : Fin 27) : Product :=
  fun x y => A i x * B y i

private theorem located {c : Fin 6} {A : Fin 27 → Left → K} {B : Code} {i : Fin 27}
    (hm : dyad A B i ∈ space c) (hn : sample c (dyad A B i) ≠ 0) : i ∈ sites c B := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
  let b : Rect →ₗ[K] K := (LinearMap.proj i).comp B
  have he := detected (d := probe c k) (a := A i) (b := b)
    (by rw [chart_probe]; exact hm) hk
  obtain ⟨j, hj⟩ := line_test c k (b (Y (probe c k) 11))
  refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ?_⟩⟩
  intro y hy
  change b y = 0
  rw [he]
  change (∑ r, dotProduct (inputB _ r) (y r)) = 0
  apply Finset.sum_eq_zero
  intro r _
  rcases hj r with hz | hz
  · rw [hz, zero_dotProduct]
  · rw [hz, dotProduct_comm]
    exact ((mem_widthPlane _ _ _).mp hy r).1

/-- No family of products with at most one right factor per pure width
can span any of the six spaces. This covers redundant generating sets too. -/
theorem exclude (c : Fin 6) (A : Fin 27 → Left → K) (B : Code) (J : Slots) (hb : lineOne B) :
    Submodule.span K (Set.range fun i : J => dyad A B i) ≠ space c := by
  intro he
  let f (i : sites c B) := sample c (dyad A B i)
  let T := Submodule.span K (Set.range f)
  have hs : (space c).map (sample c) ≤ T := by
    rw [← he, Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change sample c (dyad A B i) ∈ T
    by_cases hz : sample c (dyad A B i) = 0
    · rw [hz]; exact T.zero_mem
    have hm : dyad A B i ∈ space c := by
      rw [← he]
      exact Submodule.subset_span ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨i, located hm hz⟩, rfl⟩
  rw [full_image] at hs
  have hd := (Submodule.finrank_mono hs).trans (finrank_range_le_card f)
  rw [finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hd
  exact Nat.not_succ_le_self _ (hd.trans (sites_card c hb))

end Lower28.SixSpaces
