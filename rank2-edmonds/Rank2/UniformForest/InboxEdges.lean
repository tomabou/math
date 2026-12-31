import Rank2.UniformForest.BeaconSignals
import Rank2.UniformForest.GuardLane
import Rank2.Forest.Flight

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue UniformDense
open scoped Classical

namespace Inbox
variable {D : Support m} {l : Layout Y} {o : Report Y} {r₀ : Ref Y}
    {x : Pointers Y.forest.active p} {t : Ticket o}
    {v : Vote m p}
    {n₀ : Notes m p}

open Forest.Micro

abbrev Signal (t : Ticket o) := Beacon.Signals t.output.view.deck

@[macro_inline] def present (v : Vote m p) (i : Fin m) := (v.outside.get i).isSome

theorem present_eq (v : Vote m p) (i : Y.nodes) :
    present v (atRoot Y i) = true ↔ i ∈ (v.view Y).outside := by
  simp [present,Reserve.vote,Vote.view,Reserve.positive]

@[macro_inline] def edge (r : Ref Y) (t : Ticket o) (b : Signal t) :
    Option (StripTest m p) :=
  if hi : present o.exterior r.root then
    let v : Marked (o.exterior.view Y).outside :=
      ⟨r,(present_eq _ _).mp (r.ok ▸ hi)⟩
    let f := Lists.face t.proposal.short v
    let c := (ray o.exterior v).pair.c
    some ⟨f.r,f.j,if f.f then c else Board.live,if f.g then c else Board.live,f.mode⟩
  else
    (b.data.get r.root).map fun a => ⟨a.i,a.j,Board.live,Board.live,a.mode⟩

theorem edge_eq (r : Ref Y) (t : Ticket o) (b : Signal t)
    (h : r.idx ∈ Visit.outgoing (t.view A)) :
    edge r t b = some (Visit.call (t.view A) ⟨r.idx,h⟩) := by
  have hp : present o.exterior r.root = true ↔ r.idx ∈ (o.exterior.view Y).outside := by
    rw [r.ok]
    exact present_eq ..
  rw [edge,Visit.call,Visit.callFrom]
  by_cases hv : r.idx ∈ (o.exterior.view Y).outside
  · rw [dite_eq_left (hp.mpr hv),dite_eq_left (show r.idx ∈ o.view.first.outside from hv)]
    dsimp only
    rw [Lists.face_eq,ray_ok]
    rfl
  rw [dite_eq_right (mt hp.mp hv),dite_eq_right (show r.idx ∉ o.view.first.outside from hv),r.ok]
  have ht := (Finset.mem_union.mp h).resolve_left hv
  rw [Beacon.ready b r.job.spec ht]
  rfl

theorem edge_none (r : Ref Y) (t : Ticket o) (b : Signal t)
    (h : r.idx ∉ Visit.outgoing (t.view A)) :
    edge r t b = none := by
  have hh := mt (Finset.mem_union).mpr h
  have hp : ¬present o.exterior r.root = true := by
    rw [r.ok]
    exact mt (present_eq ..).mp (fun hn => hh (.inl hn))
  rw [edge,dite_eq_right hp,r.ok,Beacon.quiet b r.job.spec (fun hn => hh (.inr hn))]
  rfl

end Inbox
end Rank2.UniformForest.Interior
