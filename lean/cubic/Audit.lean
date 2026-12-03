module
import Exclude27
import Lower28.SixOrbits
import Lower28.RowSplit
import Lower28.RankTwoEnd
import Lean.Util.CollectAxioms

open Lean Elab Command
open Lower28

private theorem archived_caps : ThinCaps := Lower28.caps_of_rr HC.rr_all

#check (Lower28.archived_cube : Cube23)
#check (Lower28.archived_point : CubePoint)
#check (Lower28.archived_planes : CubePlanes)
#check (archived_caps : ThinCaps)
#check (Lower28.archived_pair : PairBounds)
#check (Lower28.row_point_proved : RowPoint)
#check (Lower28.marked_point_proved : MarkedRowPoint)
#check (Lower28.exclude27_of_full : RowFull → ¬ HasAlgorithm 27)
#check (Lower28.nonempty_four_of_algorithm : HasAlgorithm 27 → Nonempty FourCase)
#check Lower28.forced_four
#check Lower28.FourCase.labels
#check Lower28.FourCase.simultaneous_minors
#check Lower28.Pencil.lower_bound
#check Lower28.Pencil.upper_bound
#check Lower28.Pencil.exclude_four
#print Lower28.HasAlgorithm
set_option pp.fullNames true in
#check (Lower28.rank_ge_28 : ∀ {n : ℕ}, HasAlgorithm n → 28 ≤ n)
#check (Lower28.exclude27 : ¬ HasAlgorithm 27)
#check Lower28.bilinear_rank_ge_28

#print axioms R22K.Final.rank_ge_23
#print axioms Lower28.archived_cube
#print axioms Lower28.archived_point
#print axioms Lower28.archived_planes
#print axioms archived_caps
#print axioms Lower28.archived_pair
#print axioms Lower28.exclude27_of_rows
#print axioms Lower28.marked_point_proved
#print axioms Lower28.forced_four
#print axioms Lower28.Pencil.exclude_four
#print axioms Lower28.rank_ge_28
#print axioms Lower28.exclude27
#print axioms Lower28.bilinear_rank_ge_28

run_cmd do
  let expected : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[``R22K.Final.rank_ge_23, ``Lower28.archived_cube,
    ``Lower28.archived_point, ``Lower28.archived_planes, ``archived_caps,
    ``Lower28.archived_pair, ``Lower28.exclude27_of_rows, ``Lower28.exclude27_of_full,
    ``Lower28.row_point_proved, ``Lower28.marked_point_proved,
    ``Lower28.MarkedRankTwo.exclude_profile, ``Lower28.SixSpaces.exclude_orbits,
    ``Lower28.RowSplit.four_le_rankTwoSlots, ``Lower28.FourCase.labels,
    ``Lower28.FourCase.simultaneous_minors, ``Lower28.FourCase.exterior_distance,
    ``Lower28.forced_four, ``Lower28.nonempty_four_of_algorithm, ``Lower28.Pencil.lower_bound,
    ``Lower28.Pencil.upper_bound, ``Lower28.Pencil.exclude_four,
    ``Lower28.rank_ge_28, ``Lower28.exclude27, ``Lower28.bilinear_rank_ge_28]
  for decl in declarations do
    let actual ← Lean.collectAxioms decl
    unless actual.size == expected.size && expected.all actual.contains do
      throwError "Unexpected axioms for {decl}. Expected {expected.toList}, found {actual.toList}."
  logInfo "All axiom checks passed."
