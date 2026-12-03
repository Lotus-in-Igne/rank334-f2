module
public import Lower28.RowPointProof
public import Lower28.GlobalLight

@[expose] public section
namespace Lower28

/-- Orient the two rectangular slots so the four-site test lies in C. -/
structure FourCase where
  A : Labels
  B : Code
  C : Code
  u : Vec
  v : Wide
  ht : Identities A B C
  hw : wt (C (lineMap u v)) = 4
  hB : lineOne B
  hC : lineOne C

namespace FourCase

variable (F : FourCase)

def active : Slots := hits (F.C (lineMap F.u F.v))

def exterior : Slots := F.activeᶜ

theorem card_active : F.active.card = 4 := F.hw

theorem card_exterior : F.exterior.card = 23 := by
  rw [exterior, Finset.card_compl, Fintype.card_fin, card_active]

theorem test_ne_zero : lineMap F.u F.v ≠ 0 := by
  intro h
  have hw := F.hw
  simp [h, wt, hits] at hw

theorem hu : F.u ≠ 0 := by
  intro h
  apply F.test_ne_zero
  ext
  simp [h, lineMap]

theorem hv : F.v ≠ 0 := by
  intro h
  exact F.test_ne_zero (by rw [h, map_zero])

theorem active_iff (hp : CubePoint) (i : Fin 27) :
    i ∈ F.active ↔ ∀ X ∈ rowCut F.u, squarePair (F.A i) X = 0 :=
  MarkedFull.four_sites F.ht F.hB hp marked_point_proved F.hw i

def label (i : Fin 27) (X : rowCut F.u) : K := squarePair (F.A i) X

theorem labels (hp : CubePoint) :
    (∀ i ∉ F.active, F.label i ≠ 0) ∧ Set.InjOn F.label (↑F.exterior : Set (Fin 27)) :=
  MarkedFull.four_exterior_labels F.ht F.hB hp marked_point_proved F.hw

theorem exterior_distance (hp : CubePoint) {Y : Rect} (hy : Y ∈ pure F.u)
    (hn : Y ≠ 0) (hd : Y ≠ lineMap F.u F.v) :
    5 ≤ (hits (F.C Y) \ F.active).card :=
  MarkedFull.four_exterior_distance F.ht F.hB hp marked_point_proved F.hw hy hn hd

/-- Both restrictions of a four-site test attain the respective bounds. -/
theorem simultaneous_minors (hp : CubePoint) :
    let V := onSlots F.B F.exterior
    V ≤ colCut F.v ∧ dim V = 8 ∧
    (∃ J D, Minor F.A F.B D J (rowCut F.u) ⊤ ∧ J.card = 20) ∧
    (∃ J D, Minor F.A F.B D J ⊤ V ∧ J.card = 21) := by
  obtain ⟨_, hsub, ha | hb⟩ :=
    MarkedFull.light_cases F.ht F.hB hp marked_point_proved F.test_ne_zero
      (F.hw.le.trans (by decide))
  · exact ⟨hsub, ha.2.2⟩
  · exact absurd (F.hw.symm.trans hb.1) (by decide)

end FourCase

theorem four_case_of_identities {A : Labels} {B C : Code} (ht : Identities A B C)
    (hc : Cube23) (hp : CubePoint) (hpl : CubePlanes) (hpair : PairBounds) :
    Nonempty FourCase := by
  have ht' := transpose_identities ht
  have hb := line_one_of_cube ht hc
  have hc' := line_one_of_cube ht' hc
  rcases MarkedFull.four_of_identities ht hc hp hpl hpair marked_point_proved with
    ⟨u, v, h⟩ | ⟨u, v, h⟩
  · exact ⟨⟨flip A, C, B, u, v, ht', h, hc', hb⟩⟩
  · exact ⟨⟨A, B, C, u, v, ht, h, hb, hc'⟩⟩

end Lower28
