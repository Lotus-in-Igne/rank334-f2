module
public import Lower28.Pencil
public import Lower28.FourTen

@[expose] public section
namespace Lower28.Pencil

theorem facts_of_tables (cube : Cube23) (point : CubePoint)
    (planes : CubePlanes) (pair : PairBounds) : Facts where
  cube := cube
  point := point
  planes := planes
  pair := pair
  six ht := FourTen.plane_six_four ht cube point pair marked_point_proved
  nine ht := FourTen.silent_nine_four ht cube point pair marked_point_proved
  gap := by
    intro A B C ht u Z hZ hn
    obtain ⟨v, rfl⟩ := hZ
    by_cases hw : 8 ≤ wt (C (lineMap u v))
    · exact .inr hw
    rcases (MarkedFull.light_cases ht (line_one_of_cube ht cube) point
      marked_point_proved hn (by omega)).2.2 with h | h
    · exact .inl h.1
    · exact False.elim (FourTen.no_seven ht cube point pair marked_point_proved planes u v h.1)

end Lower28.Pencil
