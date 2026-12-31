import Rank2.UniformForest.InboxPin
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


@[macro_inline] def obtainPin (l : Layout Y) (t : Ticket o)
    (i : Fin m) : Fin 2 :=
  match (l.physical.read i).owner.bind (pick l o) with
  | none => 0
  | some j => localPin l t j i

@[macro_inline] def pinned (l : Layout Y) (t : Ticket o) :=
  fill fun i => Run.step (obtainPin l t i) 192

theorem pinned_ok (l : Layout Y) (t : Ticket o) :
    Post (pinned l t) (fillW m 192) 0
      (fun v => ∀ i, v.get i = obtainPin l t i) :=
  fill_ok (f:=fun i => Run.step (obtainPin l t i) 192)
    (P:=fun i y => y=obtainPin l t i) (w:=192) (b:=0) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)

abbrev PinSet (l : Layout Y) (t : Ticket o) (z : Vector (Fin 2) m) :=
  ∀ i, z.get i = obtainPin l t i

theorem pin_ok (l : Layout Y) (t : Ticket o)
    {z : Vector (Fin 2) m} (hz : PinSet l t z)
    (j : Participant o) (i : Fin m)
    (hi : Y.forest.set j.val.idx i = true) :
    z.get i = (t.proposal.long.record j).pins (Component.points_cover _) i := by
  obtain ⟨u,hu,he⟩ := picked l o (which j)
  rw [hz,obtainPin,l.valid.name _ _ hi,Option.bind_some]
  change (match pick l o (atRoot Y (which j).val) with
    | none => 0 | some u => localPin l t u i) = _
  rw [hu]
  dsimp only
  rw [localPin_eq, t.proposal.long.record_eq UnitW u,t.proposal.long.record_eq UnitW j]
  exact congrArg (fun a : Chosen o =>
    ((t.proposal.long.sealedView UnitW).record a).1.pins
      (Component.points_cover (Y.forest.set a.val)) i) he
end Inbox
end Rank2.UniformForest.Interior
