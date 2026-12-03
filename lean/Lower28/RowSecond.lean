module
public import Lower28.RowOrbits
public import Lower28.MarkedRankTwo

@[expose] public section

open scoped BigOperators Matrix

namespace Lower28

open MarkedRankTwo (Label Column O bit dotMask columnValue paint product Spans)

private def flagNormal : RowBox := !![0, 1, 0; 0, 0, 1]

private def flagColumnChange : RowChange 3 :=
  ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], !![0, 0, 1; 1, 0, 0; 0, 1, 0],
    by decide +kernel, by decide +kernel⟩

private theorem flagNormal_change :
    Matrix.of rowRankTwoNormal =
      (1 : RowChange 2).val * Matrix.of flagNormal * flagColumnChange.valᵀ := by
  decide +kernel

/-- The physical input for the five flag coordinates in order `1, 2, 24, 44, 8`. -/
private def flagInput (x : Label) : RowBox :=
  !![bit x.val 0, bit x.val 3, bit x.val 2;
     bit x.val 1, bit x.val 2 + bit x.val 3 + bit x.val 4, bit x.val 3]

private theorem flagInput_mem (x : Label) : flagInput x ∈ rowHyperplane flagNormal := by
  change (∑ r, ∑ t, flagNormal r t * flagInput x r t) = 0
  simp [flagNormal, flagInput, Fin.sum_univ_two, Fin.sum_univ_three, CharTwo.add_self_eq_zero]

/-- The five evaluations of a left factor on the ordered flag basis, packed into a mask. -/
private def flagLabel (a : RowBox) : Label :=
  ⟨(a 0 0).val + 2 * (a 1 0).val + 4 * (a 0 2 + a 1 1).val +
    8 * (a 0 1 + a 1 1 + a 1 2).val + 16 * (a 1 1).val, by
    have h₀ := ZMod.val_lt (a 0 0)
    have h₁ := ZMod.val_lt (a 1 0)
    have h₂ := ZMod.val_lt (a 0 2 + a 1 1)
    have h₃ := ZMod.val_lt (a 0 1 + a 1 1 + a 1 2)
    have h₄ := ZMod.val_lt (a 1 1)
    omega⟩

private theorem flagLabel_pair : ∀ (a : RowBox) (x : Label),
    rowPair a (flagInput x) = if dotMask (flagLabel a).val x.val then 1 else 0 := by
  decide +kernel

private def flagColumn (y : Column) : Vec := ![bit y.val 0, bit y.val 1, bit y.val 2]

private theorem flagColumn_value : ∀ (x : Label) (y : Column) (r : Fin 2),
    (∑ t, flagInput x r t * flagColumn y t) = bit (columnValue x y).val r.val := by
  decide +kernel

private theorem flagSlice (x : Label) (y : Column) (w : Wide) (r : Fin 2) (k : Fin 4) :
    rowTensor (flagInput x) (lineMap (flagColumn y) w) (Matrix.single r k 1) =
      bit (columnValue x y).val r.val * w k := by
  change (∑ i, ∑ t, ∑ j, flagInput x i t * (flagColumn y t * w j) *
    Matrix.single r k (1 : K) i j) = _
  simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← flagColumn_value x y r, Finset.sum_mul]
  simp only [mul_assoc]

private theorem spans_of_rowMinor {A : RowLabels} {B : Code} {C : RowOutput →ₗ[K] Word}
    {J : Slots} (hm : RowMinor A B C J (rowHyperplane flagNormal)) :
    ∃ (a : J → Label) (c : J → O), Spans a c := by
  let a (s : J) := flagLabel (A s)
  let c (s : J) : O :=
    (fun k => C (Matrix.single 0 k 1) s, fun k => C (Matrix.single 1 k 1) s)
  refine ⟨a, c, ?_⟩
  intro y w
  let Y := lineMap (flagColumn y) w
  have coord (x : Label) (r : Fin 2) (k : Fin 4) :
      (∑ s : J, rowPair (A s) (flagInput x) * B Y s * C (Matrix.single r k 1) s) =
        bit (columnValue x y).val r.val * w k := by
    rw [Finset.sum_coe_sort J
      (fun s => rowPair (A s) (flagInput x) * B Y s * C (Matrix.single r k 1) s)]
    exact (hm _ (flagInput_mem x) Y (Matrix.single r k 1)).trans (flagSlice x y w r k)
  have slot (x : Label) (s : J) :
      B Y s • product (a s) (c s) x = (rowPair (A s) (flagInput x) * B Y s) • c s := by
    rw [flagLabel_pair]
    change B Y s • (if dotMask (a s).val x.val then c s else 0) =
      ((if dotMask (a s).val x.val then 1 else 0) * B Y s) • c s
    split <;> simp
  have expansion :
      (∑ s : J, B Y s • product (a s) (c s)) = fun x => paint (columnValue x y) w := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, slot]
    ext1
    · funext k
      simpa only [Prod.fst_sum, Prod.smul_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, c, paint, Fin.val_zero] using coord x 0 k
    · funext k
      simpa only [Prod.snd_sum, Prod.smul_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, c, paint, Fin.val_one] using coord x 1 k
  rw [← expansion]
  exact Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- The span bound for the flag coordinates yields the rank-two row bound. -/
theorem row_second_of_spans
    (h : ∀ {ι : Type} [Fintype ι] (a : ι → MarkedRankTwo.Label) (c : ι → MarkedRankTwo.O),
      MarkedRankTwo.Spans a c → 19 ≤ Fintype.card ι) : RowPointAt rowRankTwoNormal := by
  intro A B C J _ hm
  obtain ⟨a, c, hc⟩ := spans_of_rowMinor (rowMinor_change 1 flagColumnChange flagNormal_change hm)
  simpa only [Fintype.card_coe] using h a c hc

end Lower28
