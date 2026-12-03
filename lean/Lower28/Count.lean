module
public import Lower28.Basic

@[expose] public section

open scoped BigOperators
namespace Lower28

private def dirs : Finset Vec := Finset.univ.erase 0

private theorem count_dirs : dirs.card = 7 := by
  simp [dirs, Vec, K]

private theorem hits_per_slot : ∀ z : Vec,
    (dirs.filter fun x => dotProduct z x ≠ 0).card ≤ 4 := by
  decide +kernel

theorem common_normal : ∀ x y : Vec,
    ∃ p : Vec, p ≠ 0 ∧ dotProduct p x = 0 ∧ dotProduct p y = 0 := by
  decide +kernel

theorem two_normals : ∀ x y : Vec, x ≠ 0 → y ≠ 0 → x ≠ y →
    ∃ v : Vec, v ≠ 0 ∧ ∀ z : Vec,
      dotProduct z x = 0 → dotProduct z y = 0 → z = 0 ∨ z = v := by
  decide +kernel

private theorem upper (α : Row) : (∑ x ∈ dirs, wt (response α x)) ≤ 108 := by
  simp only [wt, hits, response, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i : Fin 27, 4 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Finset.card_eq_sum_ones, Finset.sum_filter] using hits_per_slot (α i)
    _ = 108 := by simp

/-- One exceptional direction is too few in a row of 27 positions. -/
theorem contradiction_of_weights (α : Row)
    (hlo : ∀ x ≠ 0, 4 ≤ wt (response α x))
    (huniq : ∀ x y : Vec, x ≠ 0 → y ≠ 0 →
      wt (response α x) < 18 → wt (response α y) < 18 → x = y) : False := by
  classical
  let low := dirs.filter fun x => wt (response α x) < 18
  have few : low.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [low, Finset.mem_filter, dirs, Finset.mem_erase] at hx hy
    exact huniq x y hx.1.1 hy.1.1 hx.2 hy.2
  have hs : 7 * 18 ≤ (∑ x ∈ dirs, wt (response α x)) + low.card * 14 := by
    have h : (∑ _x ∈ dirs, 18) ≤
        ∑ x ∈ dirs, (wt (response α x) + if wt (response α x) < 18 then 14 else 0) := by
      apply Finset.sum_le_sum
      intro x hx
      have := hlo x (Finset.mem_erase.mp hx).1
      split_ifs <;> omega
    simpa only [Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, Nat.cast_id, count_dirs, low] using h
  have := upper α
  omega

end Lower28
