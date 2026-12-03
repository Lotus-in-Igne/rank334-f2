module
public import Lower28.MaskData
public import Lower28.Thin

@[expose] public section

open scoped BigOperators
namespace Lower28

abbrev Six := Fin 64

def thinOf (x : Six) : Thin := fun i j =>
  if x.val.testBit (2*i.val + j.val) then 1 else 0

def highMask : ℕ := 0x6ff6fafaffcc6ac0
def poolMask (x : Fin 64) : ℕ :=
  let z : ℕ := (if x.val < 32 then
    (if x.val < 16 then
    (if x.val < 8 then
    0xd00044044012d416104804440070147c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else
    0x8088018400b081bc88080d0008128d1a0000000000000000b00021042022b1260000000000000000120807000222172a0000000000000000)
  else
    (if x.val < 24 then
    0xd04440421d416840144040007147c00000000000000000000000000000000d44d040400110426100104044477840c00000000000000000000000000000000
  else
    0xb18d01040021011611012104000781bc1101070004218d1a9f09050000030530000d01840111b1268001010421b7110c84010d000111172a000905000f339500))
  else
    (if x.val < 48 then
    (if x.val < 40 then
    0xb01110812d4168021011100b0147c80014d170012101a000905f500309030b22b0101002204260000000000000000100127270022802a0000000000000000
  else
    0xd81b04010012011610110421007081bc1011000740128d1a90f9000500300530000b04210222b1260000000000000000802100072022172a0000000000000000)
  else
    (if x.val < 56 then
    0xb00011018021d41612081101000b147c1008174d0021101a9000f5050003903000000000000000008008010188bb840c80088d8d0011802a0000000000000000
  else
    0x88088401000b81bc8088000d80218d1a0000000000000000d00084011011b12610080401127b110c1048000d1011172a90000005f0339500)))
  (z >>> (64 * (x.val % 8))) &&& 0xffffffffffffffff


/-- Bit x of a mask represents the six-bit row-major label x. -/
def mark (d : ℕ) (x : Six) : Prop := d.testBit x.val = true
instance (d : ℕ) (x : Six) : Decidable (mark d x) := inferInstanceAs (Decidable (d.testBit x.val = true))

def ThinCaps : Prop :=
  ∀ (A : Labels) (b : Fin 27 → Six) (C : ThinLabels) (J : Slots),
    ThinFormula A (thinOf ∘ b) C J → J.card = 15 →
    (∀ k : Fin 245, (J.filter (fun i => mark (pairMask k) (b i))).card ≤ 1) ∧
    (∀ k : Fin 504, (J.filter (fun i => mark (quadMask k) (b i))).card ≤ 3)

def MaskCovers : Prop :=
  ∀ D : Finset Six, D.card = 15 → 0 ∉ D → 3 ≤ (D.filter (mark highMask)).card →
    (∀ k : Fin 245, (D.filter (mark (pairMask k))).card ≤ 1) →
    (∀ k : Fin 504, (D.filter (mark (quadMask k))).card ≤ 3) →
    ∃ l : Six, mark highMask l ∧ ∀ d ∈ D, mark (poolMask l) d

end Lower28
