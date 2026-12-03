module
public import Lower28.Capacity
public import Lower28.Fibre
public import Lower28.Scalar
public import Lower28.Simplex
public import Lower28.Model
public import Lower28.Count

@[expose] public section

open scoped BigOperators
namespace Lower28

def Exterior (α : Row) (x : Vec) : Slots := (hits (response α x))ᶜ

private theorem exterior_size (α : Row) (x : Vec) :
    (Exterior α x).card + wt (response α x) = 27 := by
  have h := Finset.card_le_univ (hits (response α x))
  rw [Fintype.card_fin] at h
  simp [Exterior, wt, Finset.card_compl, Nat.sub_add_cancel h]

private theorem dim_mono' {U V : Submodule K Rect} (h : U ≤ V) : dim U ≤ dim V :=
  Submodule.finrank_mono h

private theorem small_pure {L : Code} (hfull : fullLine L) {u : Vec} (hu : u ≠ 0)
    {I : Slots} (hI : I.card ≤ 16) {U : Submodule K Rect}
    (hU : U ≤ onSlots L I) (hV : U ≤ pure u) : dim U ≤ 3 := by
  by_contra hh
  have hd : dim (pure u) ≤ dim U := by rw [pure_dim hu]; omega
  have heq : U = pure u := Submodule.eq_of_le_of_finrank_le hV hd
  have := hfull u hu I (heq ▸ hU)
  omega

theorem nine {B C : Code} {p : Vec} {α : Row} (hp : p ≠ 0)
    (ht : RowIdentity p α B C) (hb : distance8 B) (hc : distance8 C)
    (hfull : fullLine B) (v : Vec) (hv : v ≠ 0) : (fibre α v).card ≤ 9 := by
  let I := fibre α v
  have hb1 := capacity B I hb
  have hc1 := capacity C I hc
  have hq : dim (onSlots C I ⊓ plane p) ≤ dim (onSlots C I) := dim_mono' inf_le_left
  have hu : onSlots B I ≤ pure v := fibre_pure hp hv ht
  have hb2 : dim (onSlots B I) ≤ 4 := (dim_mono' hu).trans_eq (pure_dim hv)
  have hb3 : I.card ≤ 16 → dim (onSlots B I) ≤ 3 :=
    fun hi => small_pure hfull hv hi le_rfl hu
  have hN : I.card ≤ 7 + dim (onSlots B I) + dim (onSlots C I ⊓ plane p) :=
    fibre_bound hp hv ht
  change I.card ≤ 9
  unfold cap at hb1 hc1
  split_ifs at hb1 hc1 <;> omega

theorem eleven {B C : Code} {p : Vec} {α : Row} (hp : p ≠ 0)
    (ht : RowIdentity p α B C) (hb : distance8 B) (hc : distance8 C)
    (hfull : fullLine B) (v : Vec) (hv : v ≠ 0) : (fibre α v).card ≤ 11 :=
  (nine hp ht hb hc hfull v hv).trans (by decide)

def ShortBound (A : Labels) (C : Code) : Prop :=
  ∀ {p x : Vec}, p ≠ 0 → x ≠ 0 → ∀ {I : Slots}, I ⊆ Exterior (project A p) x →
    I.card ≤ 15 → dim (onSlots C I) ≤ 3

private theorem exterior_bound {A : Labels} {C : Code} {p x : Vec}
    (hp : p ≠ 0) (hx : x ≠ 0) (hl : ShortBound A C) :
    let J := Exterior (project A p) x
    (J.card ≤ 15 → dim (onSlots C J) ≤ 3) ∧
    (J.card = 16 → dim (onSlots C J) ≤ 4) := by
  let J := Exterior (project A p) x
  have hs {I : Slots} (hi : I ⊆ J) (hn : I.card ≤ 15) : dim (onSlots C I) ≤ 3 :=
    hl hp hx hi hn
  refine ⟨hs (Finset.Subset.refl J), fun hn => ?_⟩
  change J.card = 16 at hn
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  have hm := hs (Finset.erase_subset i J) (by rw [Finset.card_erase_of_mem hi, hn])
  have hd := dim_le_card_add C {i} (onSlots C J) (onSlots C (J.erase i)) (by
    intro Y hY hzero j hj
    by_cases e : j = i
    · exact hzero j (by simp [e])
    · exact hY j (fun hall => hj (Finset.mem_erase.mpr ⟨e, hall⟩)))
  rw [Finset.card_singleton] at hd
  change dim (onSlots C J) ≤ 4
  omega

theorem low_large {A : Labels} {B C : Code} {p x : Vec}
    (hp : p ≠ 0) (hx : x ≠ 0) (ht : Identities A B C)
    (hb : distance8 B) (hc : distance8 C)
    (hl : ShortBound A C) (hr : ShortBound (flip A) B)
    (hweight : wt (response (project A p) x) < 18) :
    5 ≤ dim (onSlots C (Exterior (project A p) x)) := by
  let J := Exterior (project A p) x
  have he : Exterior (project (flip A) x) p = J := by
    unfold Exterior
    rw [project_flip]
    rfl
  obtain ⟨cb1, cb2⟩ := exterior_bound hp hx hl
  obtain ⟨bb1, bb2⟩ := exterior_bound hx hp hr
  rw [he] at bb1 bb2
  have hn := exterior_size (project A p) x
  obtain ⟨h4, hy, hB, hC⟩ := scalar hp hx (ht p)
  have hb8 := (dim_mono' hB).trans_eq (plane_dim hx)
  have hb1 := capacity B J hb
  have hc1 := capacity C J hc
  change 20 ≤ _ + dim (onSlots B J) + dim (onSlots C J) at hy
  change dim (onSlots B J) ≤ 8 at hb8
  change J.card + _ = 27 at hn
  change J.card ≤ 15 → dim (onSlots C J) ≤ 3 at cb1
  change J.card = 16 → dim (onSlots C J) ≤ 4 at cb2
  change 5 ≤ dim (onSlots C J)
  unfold cap at hb1 hc1
  split_ifs at hb1 hc1 <;> omega

private theorem intersection_small {α : Row} {C : Code} {x y : Vec}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hc : distance8 C)
    (hf : ∀ v ≠ 0, (fibre α v).card ≤ 11) :
    dim (onSlots C (Exterior α x) ⊓ onSlots C (Exterior α y)) ≤ 1 := by
  obtain ⟨v, hv, he⟩ := two_normals x y hx hy hxy
  have hi : onSlots C (Exterior α x) ⊓ onSlots C (Exterior α y) ≤ onSlots C (fibre α v) := by
    intro Y hY i hi
    by_cases e : dotProduct (α i) x = 0
    · by_cases f : dotProduct (α i) y = 0
      · exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he (α i) e f⟩)).elim
      · exact hY.2 i (by simp [Exterior, hits, response, f])
    · exact hY.1 i (by simp [Exterior, hits, response, e])
  have hd := (dim_mono' hi).trans (capacity C (fibre α v) hc)
  have h11 := hf v hv
  unfold cap at hd
  split_ifs at hd <;> omega

theorem exclude_short {A : Labels} {B C : Code}
    (ht : Identities A B C) (hb : distance8 B) (hc : distance8 C)
    (hfb : fullLine B)
    (hl : ShortBound A C) (hr : ShortBound (flip A) B) : False := by
  let p : Vec := fun _ => 1
  have hp : p ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  apply contradiction_of_weights (project A p)
  · exact fun x hx => (scalar hp hx (ht p)).1
  intro x y hx hy h₁ h₂
  by_contra hxy
  let U := onSlots C (Exterior (project A p) x)
  let V := onSlots C (Exterior (project A p) y)
  have hU : 5 ≤ dim U := low_large hp hx ht hb hc hl hr h₁
  have hV : 5 ≤ dim V := low_large hp hy ht hb hc hl hr h₂
  have hsum : U ⊔ V ≤ plane p :=
    sup_le (scalar hp hx (ht p)).2.2.2 (scalar hp hy (ht p)).2.2.2
  have h8 := (dim_mono' hsum).trans_eq (plane_dim hp)
  have h1 : dim (U ⊓ V) ≤ 1 := intersection_small hx hy hxy hc (eleven hp (ht p) hb hc hfb)
  have he : dim (U ⊔ V) + dim (U ⊓ V) = dim U + dim V :=
    Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

end Lower28
