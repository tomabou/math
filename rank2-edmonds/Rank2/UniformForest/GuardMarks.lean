import Rank2.UniformForest.GuardPairs
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue
open scoped Classical

namespace Protect
variable {D : Support m} {i j : Fin m} {z : Fin m → Fin 2}
    {l : Layout Y} {o : Ref Y}

open Ports
variable {a₀ : Archive Y}

open Circuit.Duo

def localRules (f : Fin m → Bool) (z : Fin m → KeyVec m (Channel p) Unit)
    {u v : Fin m} (x y : Mark (Fin p) u v) : Travel.Rules m p :=
  [x.test (Board.port true) z, y.test (Board.port true) (maskedExpr f z)]

@[macro_inline] def firstAt (l : Layout Y) (v : Envelopes Y) (i : Fin m) :=
  match (v.data.get i).get (v.full i) with
  | none => []
  | some e =>
    localRules (l.area e.2.ref) (rowExpr (i,e.1)) e.2.memo.full e.2.memo.part

theorem first_eq (v : Envelopes Y) (h : a₀.second = Ports.second v) (i : Fin m) :
    firstAt l v i = a₀.step i := by
  rw [Archive.step,h,firstAt]
  change _ = match (((v.data.get i).get _).map Entry.view) with
    | none => []
    | some t => t.2.2.guards (Board.port true) (rowExpr (i,t.1))
  cases he : (v.data.get i).get (v.full i) with
  | none => rfl
  | some e =>
    dsimp only
    rw [show l.area e.2.ref = _ from funext (l.contains e.2.ref)]
    rfl

@[macro_inline] def atArrow (l : Layout Y) (u : Batch a₀.routes) (r : Arrow m p) :
    Travel.Rules m p :=
  match u.u.data.get (address r.tail r.head) with
  | none => []
  | some t => localRules (zone l.physical r.head) (detectorExpr Board.epoch r.pivot t.arm)
                t.full t.part

theorem at_eq (u : Batch a₀.routes) (h : a₀.third = results u) (i : a₀.Items) :
    atArrow l u (Arrow.pack a₀ i) = a₀.route i.1 i.2 := by
  have hp : zone l.physical (atRoot Y i.2.val) = Y.forest.set i.2.val := by
    let o := Ref.point (atRoot Y i.2.val) i.2.val rfl
    have hh := funext (l.contains o)
    rw [show o.idx = i.2.val from Ref.idx_point ..] at hh
    exact hh
  rw [atArrow]
  change (match u.u.data.get (site a₀.routes i) with
    | none => []
    | some t => localRules (zone l.physical (atRoot Y i.2.val))
        (detectorExpr Board.epoch (Y.forest.inPivot i.1) t.arm) t.full t.part) = _
  rw [u.stored,hp,Archive.route,h]
  rfl
end Protect
end Rank2.UniformForest.Interior
