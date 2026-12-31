import Rank2.Forest.Upper

/-! The height used at each interface of a live interval.
The normalization estimate always starts at the height of the
source rows, so the bound is reused unmodified on every call. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Upper
open Internal Space Meso Meso.Delay Code Run Circuit Loop Polynomial
variable {α : Type} {L m n p c h u w d b t : α → ℕ}
    {j : ∀ i, Design (m i) (n i) (p i)}


theorem entry (ha : Poly L b) (hh : Poly L h) :
    Poly L (fun i => Delay.entryH (b i) (h i)) := by
  have h₂ := Poly.const L 2
  have h₃ := Poly.const L 3
  exact (hh.add (((h₂.mul ha).mul (((hh.add hh).add h₂).add h₃)).add h₂)).add h₃

theorem prepared (hp : Poly L p) (hh : Poly L h) :
    Poly L (fun i => Rebuild.prepareH (p i) (h i)) :=
  hh.add ((hp.mul (((hh.add hh).add (Poly.const _ 2)).add (Poly.const _ 3))).add (Poly.const _ 2))

theorem predicted (hm : Poly L m) (hh : Poly L h) :
    Poly L (fun i => Forecast.high (m i) (h i)) :=
  ((((Poly.const _ 2).mul (Room.widthP hm)).mul
    (((Poly.const _ 20).mul hh).add (Poly.const _ 51))).add hh).add (Poly.const _ 7)

theorem projected (hh : Poly L h) : Poly L (fun i => 4*h i+7) :=
  ((Poly.const _ 4).mul hh).add (Poly.const _ 7)

theorem framed (hm : Poly L m) (hh : Poly L h) :
    Poly L (fun i => Renovate.limit (m i) (h i)) := by
  have hn := (Poly.const L 2).mul hm
  have ht := hn.inverse hh
  exact hh.add (ht.add (hn.times ht hh))

namespace Room

theorem read (r : Room L j) (f : Rates) (hh : Poly L h) :
    Poly L (fun i => f.readH (j i) (h i)) :=
  Poly.eval f.accessP ((hh.add r.extra).add r.side)

theorem table (r : Room L j) (f : Rates) (hh : Poly L h) :
    Poly L (fun i => f.tableH (j i) (h i)) :=
  (prepared r.right hh).add (r.read f hh)

theorem front (r : Room L j) (f : Rates) (hh : Poly L h) :
    Poly L (fun i => f.front (j i) (h i)) := by
  have ht := r.table f hh
  exact (ht.add (r.read f ht)).add (entry r.wide ht)

theorem pivots (r : Room L j) (f : Rates) (hh : Poly L h) :
    Poly L (fun i => f.pivots (j i) (h i)) := by
  have ha := projected (predicted r.side (r.front f hh))
  have hb := (Poly.const L 8).mul (widthP r.side)
  exact ha.add (hb.times (hb.inverse ha) ha)

theorem screen (r : Room L j) (f : Rates) (hh : Poly L h) :
    Poly L (fun i => f.screen (j i) (h i)) :=
  framed r.side (r.pivots f hh)

theorem feed (r : Room L j) (f : Rates) (hh : Poly L h) :
    Poly L (fun i => f.feedH (j i) (h i)) :=
  Poly.eval f.buildP ((r.side.add r.extra).add (projected (r.pivots f hh)))

theorem up (r : Room L j) (f : Rates) (hh : Poly L h) :
    Poly L (fun i => f.upH (j i) (h i)) :=
  Poly.eval f.cacheP (((r.table f hh).add r.extra).add r.side)

theorem full (r : Room L j) (f : Rates) (hh : Poly L h) :
    Poly L (fun i => f.fullH (j i) (h i)) :=
  r.read f (r.table f hh)

end Room
end Rank2.Forest.Epoch.Upper

