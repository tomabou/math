import Rank2.UniformForest.Waiting
import Rank2.Forest.Visit

/-! The reply mask is filled while unwinding the ordered scan. The
list of visited nodes is needed only for the accounting invariant. -/
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open scoped Classical
open Forest.Screening
structure Answer (Y : Memory m p) where
  source : Guard (Forest.Screening.Reply Y.nodes)
  chosen : Vector Bool m
  listed : ∀ j, chosen.get (atRoot Y j) = true ↔ j ∈ source.spec.chosen

namespace Answer

noncomputable def view (a : Answer Y) := a.source.spec

@[macro_inline] def update (o : Queue.Ref Y) (x : Vector Bool m) :=
  x.set o.root true

theorem updated (o : Queue.Ref Y) (x : Vector Bool m) (i : Y.nodes) :
    (update o x).get (atRoot Y i) = true ↔ i=o.idx ∨ x.get (atRoot Y i) = true := by
  rw [update,get_write, o.ok]
  split
  · next h => exact ⟨fun _ => .inl (distinct_roots Y h).symm,fun _ => rfl⟩
  next h =>
  have h₀ : i ≠ o.idx := fun e => h (congrArg (atRoot Y) e.symm)
  simp [h₀]

@[macro_inline] def add (a : Answer Y) (o : Queue.Ref Y) (b : Bool) : Answer Y where
  source := Guard.wrap (a.view.push o.idx b)
  chosen := if b then update o a.chosen else a.chosen
  listed i := by
    rw [Guard.spec_wrap]
    cases b <;> simp [Reply.push,updated,a.listed,view]

@[macro_inline] def initial (Y : Memory m p) (z : Vector Bool m)
    (hz : ∀ i, z.get i=false) : Answer Y :=
  ⟨Guard.wrap ⟨∅,∅⟩,z,fun i => by rw [Guard.spec_wrap];simp [hz]⟩

@[macro_inline] def only (o : Queue.Ref Y) (z : Vector Bool m) (hz : ∀ i, z.get i=false) :
    Answer Y :=
  ⟨Guard.wrap (.only o.idx),update o z,fun i => by
    rw [Guard.spec_wrap]
    simp [Reply.only,updated,hz]⟩

@[macro_inline] def emit {r : Forest.Screening.Reply Y.nodes}
    (x : Answer Y) (he : x.view=r) :
    FF' (Flow.label (A:=A) r) view c 2 :=
  (FF'.label (view:=view) x).relabel (congrArg Flow.label he)

end Answer

structure Report (Y : Memory m p) where
  exterior : Queue.Vote m p
  interior : Answer Y

noncomputable def Report.view (r : Report Y) : Visit Y :=
  ⟨r.exterior.view Y,r.interior.view⟩

end Rank2.UniformForest.Interior
