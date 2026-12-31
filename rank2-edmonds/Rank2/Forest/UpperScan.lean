import Rank2.Forest.UpperRates

/-! Dense and sparse screening both use scalar calculations of
bounded algebraic depth after computing the path predictions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Upper
open Internal Space Meso Meso.Delay Code Run Circuit Loop Polynomial
variable {α : Type} {L m n p c h u w d b t : α → ℕ}
    {j : ∀ i, Design (m i) (n i) (p i)}


theorem sample (hh : Poly L h) : Poly L (fun i => Sample.peak (h i)) :=
  ((Poly.const _ 23328).mul (hh.add (Poly.const _ 7))).add (Poly.const _ 2)

theorem sight (hh : Poly L h) : Poly L (fun i => Sight.peak (h i)) :=
  sample (projected hh)

theorem archive (hh : Poly L h) : Poly L (fun i => Archive.height (h i)) :=
  more (projected (projected hh)) (more (sight hh) (more (projected hh) (sight hh)))

theorem enter (hm : Poly L m) (hh : Poly L h) :
    Poly L (fun i => EntranceLog.peak (m i) (h i)) := by
  have ht := predicted hm hh
  have hl := more (projected ht) (more (sample ht)
    (more (archive ht) (more (projected ht) (sight ht))))
  exact more ht (more hl (projected ht))

theorem trial (hh : Poly L h) : Poly L (fun i => Micro.trialH (h i)) :=
  more hh ((Poly.const L (cap Micro.evaluate)).mul (hh.add (Poly.const _ 1)))

theorem reading (hh : Poly L h) :
    Poly L (fun i => Micro.readH (h i) (Micro.trialH (h i))) :=
  (((Poly.const _ 21).mul hh).add ((Poly.const _ 16).mul (trial hh))).add
    (Poly.const _ 113)

theorem attempt (hh : Poly L h) (n : ℕ) : Poly L (fun i => Micro.attemptH (h i) n) :=
  more (trial hh) (((Poly.const _ n).mul ((reading hh).add (Poly.const _ 7))).add
    (Poly.const _ 2))

theorem reward (hh : Poly L h) (hu : Poly L u) (hc : Poly L c) :
    Poly L (fun i => Start.rewardH (h i) (u i) (c i)) :=
  more (more (trial hh) (reading hh)) ((hu.add hc).add (Poly.const _ 3))

theorem reserve (hh : Poly L h) :
    Poly L (fun i => Reserve.pollPeak (h i) (4*h i+7)) :=
  more (more (projected hh) (sight hh)) (more (projected (projected hh)) (sight hh))

namespace Room

theorem start (r : Room L j) (f : Rates) (hh : Poly L h)
    (hu : Poly L u) (hc : Poly L c) :
    Poly L (fun i => Start.peak (m i) (f.tableH (j i) (h i)) (u i) (c i)) :=
  more (enter r.side (r.table f hh)) (reward (r.table f hh) hu hc)

theorem poll (r : Room L j) (f : Rates) (hh : Poly L h) :
    Poly L (fun i => Inspection.peak f (j i) (h i)) :=
  more (Poly.eval f.panelP ((r.side.add r.limit).add (r.pivots f hh)))
    (more ((r.full f hh).add (Poly.const _ 2)) (reserve (r.screen f hh)))

theorem scan (r : Room L j) (f : Rates) (hh : Poly L h) :
    Poly L (fun i => Inspection.scanH f (j i) (h i)) := by
  have ht := r.screen f hh
  exact more (predicted r.side (r.front f hh))
    (more (sample ht) (more (more (projected ht) (sight ht)) (r.poll f hh)))

theorem trip (r : Room L j) (f : Rates) (hh : Poly L h) (hc : Poly L c) :
    Poly L (fun i => f.tripH (j i) (c i) (h i)) := by
  have hs := (Poly.const L (500003+2*(f.c+20))).mul (widthP r.side)
  have ht := (Poly.const L 500000).mul r.side
  have hf := r.front f hh
  have hw := (hf.add (((Poly.const L 4).mul hc).add (Poly.const _ 20))).add (Poly.const _ 3)
  have ha := ((hs.add ht).add r.side).add (r.fuel.add (Poly.const _ 2))
  exact Poly.eval f.retryP (((ha.add hf).add hw).add hc)

theorem pass (r : Room L j) (f : Rates) (hh : Poly L h)
    (hc : Poly L c) (hu : Poly L u) (hd : Poly L d) :
    Poly L (fun i => Outcome.peak f (j i) (c i) (u i) (d i) (h i)) := by
  have ht := r.front f hh
  have hi := Poly.eval f.innerP (((hc.add ht).add hd).add r.side)
  have hw := more (r.scan f hh) hi
  have ha := more (attempt ht 3) (attempt ht 648)
  have hD := more ht (more (more ha hi) (r.trip f hh hc))
  have hv := r.table f hh
  have hE := more (r.full f hh) (more hv (entry r.side hv))
  exact more hw (more (reward ht hu hc) (more hD hE))

end Room
end Rank2.Forest.Epoch.Upper

