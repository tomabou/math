import Rank2.UniformForest.GuardArchive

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

open UniformDense Epoch

variable {s : Lane m p}
structure Files (s : Lane m p) where
  known : Located s.Y
  pin : Pins s.berth.pins
  annex : Annex s.book
  ledger : Ledger s.book

theorem coded (t : Located Y) :
    Coded (Y:=Y) Y.stamp t.data.notes := by
  exact Eq.mp (congrArg (fun V : Memory m p => Coded (Y:=V) V.stamp t.data.notes)
    t.model) t.data.coded

@[macro_inline] def stage (v : Files s) (z : Fin m → Fin 2) :
    Run (Travel.Rules m p) :=
  UniformDense.pass (saved v.annex v.ledger) (basic v.known.layout v.pin v.known.data.notes z)

abbrev stageW (m : ℕ) := archivePrice m + 4 + price m

theorem stage_ok (v : Files s) :
    Post (stage v z) (stageW m) 0 (fun u => u=s.guards z) := by
  unfold stage stageW
  refine (saved_ok v.annex v.ledger).pass (b':=0) ?_
  intro u hu
  subst u
  exact paid (l:=v.known.layout) (coded v.known) v.pin s.book.guards

namespace Files

variable (g : Guard (Lane m p))

@[noinline,nospecialize] def compile (v : Files g.spec) (z : Fin m → Fin 2) :=
  stage v z

theorem cost (v : Files g.spec) (z : Fin m → Fin 2) :
    Post (compile g v z) (stageW m) 0 (fun u => u=g.spec.guards z) :=
  stage_ok v

end Files
end Protect
end Rank2.UniformForest.Interior
