module
public import Lower28.ThinEncoding
public import Lower28.ThinCover
public import Lower28.MaskLogic
public import Lower28.ThinExchange
public import Lower28.ThinLift

@[expose] public section

namespace Lower28

/-- Exact two-column rank and rigidity from the square restriction certificates. -/
theorem pair_of_caps (hp : CubePoint) (hc : ThinCaps) : PairBounds := by
  apply pair_of_thin hp
  apply rigid_of_thin_cover hp
  intro A B C J ht hn
  exact thin_cover_aux hc mask_covers thinOf_bijective thinOf_zero highMask_iff
    (fun _ hl => poolMask_iff hl) (fun _ hl => pool_sizes hl) ht hn
    (fun i hi => (thin_nonzero hp ht hn i hi).2.1) (thin_heavy ht hn)

end Lower28
