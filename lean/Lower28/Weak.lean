module
public import Lower28.Basic

@[expose] public section

namespace Lower28

def distanceOn (L : Code) (U : Submodule K Rect) : Prop :=
  ∀ Y ∈ U, Y ≠ 0 → 8 ≤ wt (L Y)

def pureEight (L : Code) : Prop := ∀ v, distanceOn L (pure v)
def distance6 (L : Code) : Prop := ∀ Y ≠ 0, 6 ≤ wt (L Y)

def planeFew (L : Code) (p : Vec) : Prop :=
  ∀ Y ∈ plane p, Y ≠ 0 → wt (L Y) < 8 →
  ∀ Z ∈ plane p, Z ≠ 0 → wt (L Z) < 8 → Y = Z

def softCap (n : ℕ) : ℕ := if 6 ≤ n ∧ n ≤ 7 then 1 else if n = 11 then 2 else cap n

theorem pureEight_of_distance8 {C : Code} (h : distance8 C) : pureEight C :=
  fun _ Y _ hn => h Y hn

end Lower28
