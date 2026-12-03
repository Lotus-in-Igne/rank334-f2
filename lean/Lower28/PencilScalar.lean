module
public import Lower28.Pencil

@[expose] public section
namespace Lower28.Pencil

open scoped BigOperators Matrix
open LinearMap (ker range)

private abbrev rowMultiply (X : RowBox) : Rect →ₗ[K] RowOutput :=
  mulLeftLinearMap (Fin 4) K (Matrix.of X)

private theorem finrank_rectRows (n : ℕ) : Module.finrank K (Fin n → Wide) = n * 4 := by
  rw [Module.finrank_pi_fintype]
  simp [Wide]

private theorem mulVec_surjective_of_high {X : RowBox} (h : high X) :
    Function.Surjective (Matrix.of X).mulVecLin := by
  have hrows : LinearIndependent K (Matrix.of X).row := by
    apply linearIndependent_fin2.mpr
    change X 1 ≠ 0 ∧ ∀ a : K, a • X 1 ≠ X 0
    refine ⟨h.2.1, fun a => ?_⟩
    rcases eq_zero_or_one_of_sq_eq_self (ZMod.pow_card a) with ha | ha
    · simpa [ha] using h.1.symm
    · simpa [ha] using h.2.2.symm
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact hrows.rank_matrix.trans (Module.finrank_fin_fun K).symm

private theorem rowMultiply_surjective {X : RowBox}
    (h : Function.Surjective (Matrix.of X).mulVecLin) :
    Function.Surjective (rowMultiply X) := by
  intro W
  choose y hy using fun k : Fin 4 => h (fun r => W r k)
  refine ⟨fun t k => y k t, ?_⟩
  funext r k
  exact congrFun (hy k) r

private theorem ker_rowMultiply_eq_pure {X : RowBox} {x : Vec}
    (hx : x ≠ 0) (hs : Function.Surjective (rowMultiply X))
    (hz : (Matrix.of X).mulVecLin x = 0) : ker (rowMultiply X) = pure x := by
  have hle : pure x ≤ ker (rowMultiply X) := by
    rintro _ ⟨v, rfl⟩
    change rowMultiply X (lineMap x v) = 0
    funext r k
    change (∑ t, X r t * (x t * v k)) = 0
    simp only [← mul_assoc, ← Finset.sum_mul]
    exact mul_eq_zero_of_left (congrFun hz r) _
  apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hd := (rowMultiply X).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hd
  change Module.finrank K RowOutput + dim (ker (rowMultiply X)) = Module.finrank K Rect at hd
  rw [finrank_rectRows 2, finrank_rectRows 3] at hd
  change dim (pure x) = dim (ker (rowMultiply X))
  rw [pure_dim hx]
  omega

private theorem ker_rowMultiply_turn (X : RowBox) :
    ker (rowMultiply (turn X)) = ker (rowMultiply X) := by
  ext Y
  change (rowMultiply (turn X) Y = 0) ↔ rowMultiply X Y = 0
  have hrows (T : RowBox) :
      rowMultiply T Y = 0 ↔ evalRow (T 0) Y = 0 ∧ evalRow (T 1) Y = 0 := by
    rw [funext_iff, Fin.forall_fin_two]
    rfl
  simp only [hrows]
  change (evalRow (X 1) Y = 0 ∧ evalRow (X 0 + X 1) Y = 0) ↔ _
  have hadd : evalRow (X 0 + X 1) Y = evalRow (X 0) Y + evalRow (X 1) Y := by
    funext k
    simp [evalRow, add_mul, Finset.sum_add_distrib]
  rw [hadd]
  constructor
  · rintro ⟨h₁, h₀₁⟩
    exact ⟨by simpa [h₁] using h₀₁, h₁⟩
  · rintro ⟨h₀, h₁⟩
    simp [h₀, h₁]

private theorem rowTensor_eq_dot (X : RowBox) (Y : Rect) (Z : RowOutput) :
    rowTensor X Y Z =
      dotProduct (Function.uncurry (rowMultiply X Y)) (Function.uncurry Z) := by
  simp only [rowTensor, dotProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  change (∑ t, X r t * Y t k * Z r k) = (∑ t, X r t * Y t k) * Z r k
  rw [Finset.sum_mul]

private theorem rowOutput_eq_zero {W : RowOutput}
    (h : ∀ Z : RowOutput, dotProduct (Function.uncurry W) (Function.uncurry Z) = 0) :
    W = 0 := by
  have hz : Function.uncurry W = 0 := dotProduct_eq_zero _ fun z => h (Function.curry z)
  funext r k
  exact congrFun hz (r, k)

private def restrictCode (H : Slots) (L : Code) : Rect →ₗ[K] (H → K) where
  toFun Y i := L Y i
  map_add' Y Z := by ext i; simp
  map_smul' a Y := by ext i; simp

private theorem ker_restrictCode (H : Slots) (L : Code) :
    ker (restrictCode H L) = onSlots L Hᶜ := by
  ext Y
  change (fun i : H => L Y i) = 0 ↔ ∀ i, i ∉ Hᶜ → L Y i = 0
  simp only [funext_iff, Pi.zero_apply, Subtype.forall, Finset.notMem_compl]

private theorem live_pair (F : FourCase) (e : RowChart F.u) (X : RowBox) (Y Z : Rect) :
    let H := live (e.labels F.A) X
    dotProduct (restrictCode H F.B Y) (restrictCode H F.C Z) =
      rowTensor X Y (e.readOutput Z) := by
  let a := e.labels F.A
  calc
    _ = ∑ i, rowPair (a i) X * F.B Y i * F.C Z i := by
      change (∑ i : live a X, F.B Y i * F.C Z i) = _
      rw [Finset.sum_coe_sort (live a X) (fun i => F.B Y i * F.C Z i),
        live, hits, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      rcases eq_zero_or_one_of_sq_eq_self (ZMod.pow_card (rowPair (a i) X)) with hi | hi
      · simp [hi]
      · simp [hi]
    _ = _ := by
      simpa only [e.pair_input, e.tensor_eq, RowChart.labels, a] using
        minor_of_identities F.ht (e.input X) Submodule.mem_top Y Submodule.mem_top Z

/-- Restricting the first map to the tensor kernel places its image in the
annihilator of the second image and retains its kernel dimension. -/
private theorem sylvester {H : Slots}
    (f : Rect →ₗ[K] Module.Dual K (H → K)) (g : Rect →ₗ[K] (H → K))
    (U : Submodule K Rect) (hf : ker f ≤ U)
    (hzero : ∀ Y ∈ U, ∀ Z : Rect, f Y (g Z) = 0) :
    dim U + 12 ≤ H.card + dim (ker f) + dim (ker g) := by
  have hle : range (f.domRestrict U) ≤ (range g).dualAnnihilator := by
    rintro _ ⟨Y, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨Z, rfl⟩
    exact hzero Y Y.property Z
  have hmono := Submodule.finrank_mono hle
  have hr := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict, (Submodule.comapSubtypeEquivOfLe hf).finrank_eq] at hr
  have hs := g.finrank_range_add_finrank_ker
  rw [show Module.finrank K Rect = 12 from finrank_rectRows 3] at hs
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (range g)
  rw [Module.finrank_pi, Fintype.card_coe] at hd
  unfold dim
  omega

/-- A rank-two test gives a dimension bound on its live slots. The three
tests in the pencil share the same right kernel direction. -/
theorem scalar_two (F : FourCase) (e : RowChart F.u) (X : RowBox) (h : high X) :
    let a := e.labels F.A
    16 ≤ (live a X).card + dim (onSlots F.B (silent a X)) + dim (onSlots F.C (silent a X)) ∧
      onSlots F.C (silent a X) ≤ pure F.u ∧
      ∃ x : Vec, x ≠ 0 ∧ onSlots F.B (silent a X) ≤ pure x ∧
        onSlots F.B (silent a (turn X)) ≤ pure x ∧
        onSlots F.B (silent a (turn (turn X))) ≤ pure x := by
  let a := e.labels F.A
  let H := live a X
  let f : Rect →ₗ[K] Module.Dual K (H → K) := (dotProductBilin K K).comp (restrictCode H F.B)
  let g := restrictCode H F.C
  have hfker : ker f = onSlots F.B Hᶜ := by
    rw [← ker_restrictCode H F.B]
    ext Y
    change f Y = 0 ↔ restrictCode H F.B Y = 0
    rw [LinearMap.ext_iff]
    exact dotProduct_eq_zero_iff
  have hgker : ker g = onSlots F.C Hᶜ := ker_restrictCode H F.C
  have hleft (T : RowBox) : onSlots F.B (silent a T) ≤ ker (rowMultiply T) := by
    intro Y hY
    have hy : restrictCode (live a T) F.B Y = 0 := by
      change Y ∈ ker (restrictCode (live a T) F.B)
      rwa [ker_restrictCode]
    change rowMultiply T Y = 0
    apply rowOutput_eq_zero
    intro Z
    rw [← e.readOutput_output Z, ← rowTensor_eq_dot, ← live_pair F e T, hy, zero_dotProduct]
  have hs := mulVec_surjective_of_high h
  have hmul := rowMultiply_surjective hs
  have hread : ker e.readOutput = pure F.u :=
    ker_rowMultiply_eq_pure (X := e.w) e.ne_zero (fun Z => ⟨e.output Z, e.readOutput_output Z⟩)
      (funext e.orthogonal)
  have hright : onSlots F.C (silent a X) ≤ pure F.u := by
    intro Z hZ
    have hz : restrictCode H F.C Z = 0 := by
      change Z ∈ ker g
      rwa [hgker]
    rw [← hread]
    change e.readOutput Z = 0
    apply rowOutput_eq_zero
    intro W
    obtain ⟨Y, rfl⟩ := hmul W
    rw [dotProduct_comm, ← rowTensor_eq_dot, ← live_pair F e X, hz, dotProduct_zero]
  have hnontrivial : ker (Matrix.of X).mulVecLin ≠ ⊥ := by
    intro hb
    have hd := (Matrix.of X).mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, hb, finrank_bot] at hd
    simp only [Module.finrank_pi, Fintype.card_fin] at hd
    omega
  obtain ⟨x, hxker, hx⟩ := (Submodule.ne_bot_iff _).mp hnontrivial
  have hXker := ker_rowMultiply_eq_pure hx hmul hxker
  have hbound := sylvester f g (ker (rowMultiply X)) (hfker.symm ▸ hleft X) (by
    intro Y hY Z
    change dotProduct (restrictCode H F.B Y) (restrictCode H F.C Z) = 0
    rw [live_pair F e X, rowTensor_eq_dot, show rowMultiply X Y = 0 from hY]
    exact zero_dotProduct _)
  rw [hXker, pure_dim hx, hfker, hgker] at hbound
  refine ⟨hbound, hright, x, hx, ?_, ?_, ?_⟩
  · simpa only [hXker] using hleft X
  · simpa only [ker_rowMultiply_turn, hXker] using hleft (turn X)
  · simpa only [ker_rowMultiply_turn, hXker] using hleft (turn (turn X))

end Lower28.Pencil
