module
public import Lower28.ThinMasks

@[expose] public section

namespace Lower28

private def firstPair (x : Six) : Fin 245 := Fin.ofNat 245
  ((0xf2e2d3d0c1b2a394887c706461554a47423d383330752e682d2c2b2a294b2955241f1a1513110f0d0c0cbc9c0b0b574a0a060302010401060000080309010000
    >>> (8 * x.val)) &&& 255)

private theorem firstPair_ok : ∀ x : Six, x ≠ 0 → mark (pairMask (firstPair x)) x := by
  decide +kernel

/-- The pair restrictions force injectivity. The combinatorial certificate
then determines all but one of the sixteen labels associated with a section. -/
theorem thin_cover_aux (hc : ThinCaps) (hm : MaskCovers)
    (bij : Function.Bijective thinOf) (zero : thinOf 0 = 0)
    (rank : ∀ x, mark highMask x ↔ high (thinOf x))
    (vals : ∀ l, mark highMask l → ∀ x, mark (poolMask l) x ↔ pool (thinOf l) (thinOf x))
    (sizes : ∀ l, mark highMask l →
      (Finset.univ.filter (mark (poolMask l))).card = 16 ∧
      ((Finset.univ.filter (mark (poolMask l))).filter (mark highMask)).card = 4)
    {A : Labels} {B C : ThinLabels} {J : Slots} (ht : ThinFormula A B C J)
    (hn : J.card = 15) (hb : ∀ i ∈ J, B i ≠ 0) (hh : 3 ≤ (heavy B J).card) :
    ∃ L b, PoolCover B J L b := by
  classical
  choose b eq using (show ∀ i, ∃ x : Six, thinOf x = B i from fun i => bij.2 (B i))
  have he : thinOf ∘ b = B := funext eq
  obtain ⟨h1, h3⟩ := hc A b C J (by rw [he]; exact ht) hn
  let D := J.image b
  have nozero : 0 ∉ D := by
    rintro hz
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hz
    exact hb i hi (by rw [← eq i, heq, zero])
  have inj : Set.InjOn b (↑J : Set (Fin 27)) := by
    intro i hi j hj e
    have hn' : b i ≠ 0 := fun h => nozero (Finset.mem_image.mpr ⟨i, hi, h⟩)
    have hp := firstPair_ok (b i) hn'
    have hg := Finset.card_le_one.mp (h1 (firstPair (b i)))
    exact hg i (Finset.mem_filter.mpr ⟨hi, hp⟩) j (Finset.mem_filter.mpr ⟨hj, e ▸ hp⟩)
  have hn' : D.card = 15 := (Finset.card_image_iff.mpr inj).trans hn
  have count (d : ℕ) :
      (D.filter (mark d)).card = (J.filter (fun i => mark d (b i))).card := by
    rw [show D = J.image b from rfl, Finset.filter_image]
    apply Finset.card_image_iff.mpr
    exact inj.mono (by exact_mod_cast Finset.filter_subset (fun i => mark d (b i)) J)
  have countHigh : (D.filter (mark highMask)).card = (heavy B J).card := by
    rw [count]
    simp only [heavy, rank, eq]
  obtain ⟨l, hl, hD⟩ := hm D hn' nozero (by omega)
    (fun k => (count _).trans_le (h1 k)) (fun k => (count _).trans_le (h3 k))
  let F := Finset.univ.filter (mark (poolMask l))
  have hmem (x : Six) : x ∈ F ↔ pool (thinOf l) (thinOf x) := by simp [F, vals l hl]
  have sub : D ⊆ F := fun _ hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD _ hy⟩
  obtain ⟨hF, hH⟩ := sizes l hl
  change F.card = 16 at hF
  change (F.filter (mark highMask)).card = 4 at hH
  have gone : (F \ D).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card sub
    omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp gone
  have hm' : v ∈ F \ D := by rw [hv]; simp
  obtain ⟨hvF, hvD⟩ := Finset.mem_sdiff.mp hm'
  have recov : F = insert v D := by
    rw [← Finset.sdiff_union_of_subset sub, hv, Finset.singleton_union]
  refine ⟨thinOf l, thinOf v, (rank l).mp hl, (hmem v).mp hvF, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [← eq i]
    have hbi := Finset.mem_image_of_mem b hi
    exact ⟨fun e => hvD (bij.1 e ▸ hbi), (hmem _).mp (sub hbi)⟩
  · intro d hpool hne
    obtain ⟨x, rfl⟩ := bij.2 d
    have hF' := (hmem _).mpr hpool
    rw [recov, Finset.mem_insert] at hF'
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp (hF'.resolve_left (fun h => hne (congrArg _ h)))
    exact ⟨i, hi, by rw [← eq, e]⟩
  · intro i hi j hj e
    exact inj hi hj (bij.1 (by rw [eq, eq, e]))
  · have hn'' : v ∉ D.filter (mark highMask) := fun hh => hvD (Finset.mem_filter.mp hh).1
    rw [recov, Finset.filter_insert] at hH
    by_cases hg : mark highMask v
    · rw [if_pos hg, Finset.card_insert_of_notMem hn'', countHigh] at hH
      rw [if_pos ((rank v).mp hg)]
      omega
    · rw [if_neg hg, countHigh] at hH
      rwa [if_neg (mt (rank v).mpr hg)]

end Lower28
