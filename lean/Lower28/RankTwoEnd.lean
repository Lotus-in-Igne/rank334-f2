module
public import Lower28.FourSlices
public import Lower28.MarkedRankTwo

@[expose] public section
namespace Lower28.MarkedRankTwo

open Submodule

private def firstBits (f : Label) (i : Fin 3) : Bool :=
  dotMask f.val (![1,2,3] i)

private def lastBits (f : Label) (i : Fin 3) : Bool :=
  dotMask f.val (![20,16,28] i)

private def probes : (Label → O) →ₗ[K] FourSlices.Data where
  toFun z := (fun i => z (![1,2,3] i), fun i => z (![20,16,28] i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem eval_product (f : Label) (z : O) :
    probes (product f z) = FourSlices.dyad (firstBits f) (lastBits f) z := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

private def slice (y : Column) (w : Wide) (x : Label) := paint (columnValue x y) w

private theorem eval_target (s t u : Wide) :
    probes (slice 1 s + slice 2 t + slice 4 u) = FourSlices.target s t u := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [probes, slice, paint, columnValue, twoBits, bit, dotMask, Nat.testBit,
      FourSlices.target, FourSlices.left, FourSlices.right, FourSlices.axis]

def maxCount (f : Label) : ℕ :=
  if f ∈ ([8,12,20] : List Label) then 2 else
  if f ∈ ([1,2,3,5,9,10,13,15,22,23,27,30] : List Label) then 1 else 0

variable {ι : Type} [Fintype ι] {a : ι → Label} {c : ι → O}

private theorem filtered_le (hm : ∀ l, (Finset.univ.filter fun j => a j = l).card ≤ maxCount l)
    (P : Label → Bool) :
    (Finset.univ.filter fun j => P (a j)).card ≤
    ∑ l ∈ Finset.univ.filter (fun l => P l), maxCount l := by
  let T := Finset.univ.filter (fun l => P l)
  have h := Finset.sum_card_fiberwise_eq_card_filter Finset.univ T a
  have he : (Finset.univ.filter fun j => P (a j)) = (Finset.univ.filter fun j => a j ∈ T) := by
    ext
    simp [T]
  rw [he, ← h]
  exact Finset.sum_le_sum (fun l _ => hm l)

private theorem count_sixteen :
    (∑ l ∈ Finset.univ.filter (fun l => FourSlices.live (firstBits l) (lastBits l)),
      maxCount l) ≤ 16 := by decide +kernel

private theorem count_eight : ∀ i,
    (∑ l ∈ Finset.univ.filter (fun l => FourSlices.rest (firstBits l) (lastBits l) i),
      maxCount l) ≤ 8 := by decide +kernel

/-- The three binary directions on the common column, followed by three
rank-one tests on the other columns, exclude the surviving profile. -/
theorem exclude_profile (h : Spans a c)
    (hm : ∀ l, (Finset.univ.filter fun j => a j = l).card ≤ maxCount l) : False := by
  apply FourSlices.exclude (firstBits ∘ a) (lastBits ∘ a) c
  · have ht : ∀ f, firstBits f 0 = false ∨ firstBits f 1 = false ∨ firstBits f 2 = false := by
      decide +kernel
    exact fun j => ht (a j)
  · exact (filtered_le hm _).trans count_sixteen
  · exact fun i => (filtered_le hm _).trans (count_eight i)
  intro s t u
  have he : Submodule.map probes (span K (Set.range fun j => product (a j) (c j))) =
      span K (Set.range fun j => FourSlices.dyad ((firstBits ∘ a) j) ((lastBits ∘ a) j) (c j)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    simp only [Function.comp_def, eval_product]
  rw [← he]
  exact ⟨_, add_mem (add_mem (h 1 s) (h 2 t)) (h 4 u), eval_target s t u⟩

end Lower28.MarkedRankTwo
