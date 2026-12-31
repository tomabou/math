import Rank2.UniformForest.MainCompare
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical


open OnlineRename Link
variable {e : Departure s} {D : Swing e} {H : Draft.Shape e.flight.ledger}


open OnlineSchedule OnlineAssets
namespace Handover
variable {B₀ : Berth m p} {q u : Thin.Choice (Fin p)} {l : Thin.Choice (Line m)}
    {g : Curtain D.Z (Swing.pivot s l)}

open Swing 
universe u₀
variable {ι : Type u₀} {α : Type 1} {V : ι → Wire} {z : α → ι}
    {R : Flow A V} {N : ℕ}


open Space
variable {r : Link A e d n} {w : Code A (Expansion.Columns m p)}
    {i : Code A (Supply e q u)} {y : Code A (Extended s.I (Line m) l)}
    {k : Code A (Cup.Pair n D.Z (pivot s l))} {o : Code A g.wire}


open OnlineStrips
variable {F : Guard Rates} {J : Guard (Design m n p)}
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000
namespace Main


namespace Package
variable (g : Guard (Package A d m n p))
    (v : Resident g.spec.s) (x : Locked g.spec.D.berth)
    (fl : Flags g.spec.s.Y g.spec.e.flight.changes)
    (frames : Scan.Frames m)
    (hd : Decoded g.spec.D.H.draft frames)
    (u : Budget.Payment g.spec.D.H)
    (plan : Blueprint g.spec.f g.spec.j c t)
    (old : Inspect.Files g.spec.r.old c a)
    (he : g.spec.s.delay+g.spec.e.size ≤ g.spec.j.block)
    (switched : Reader ((g.spec.r.task g.spec.f g.spec.j he).switch g.spec.w) c a)
    (hc : 16*a+2*t+65544 ≤ c)
    (k : ExtendRows g.spec.r g.spec.D g.spec.f g.spec.j c)

@[macro_inline] def scan :
    Marks (A:=Both A (Swing.Duo m)) (RowDirectory.build g.spec.D)
      (fun _ : Budget.TransferSet g.spec.D => RowDirectory.required g.spec.D) c (Budget.tally m) :=
  Budget.build v.files.known.layout x.known.layout fl frames hd u

@[noinline,nospecialize] def read (h : K → ℕ) (y : Storage (Both A (Swing.Duo m)) K) :=
  (scan (c:=c) g v x fl frames hd u).run h y

@[noinline,nospecialize] def directory :
    Marks (A:=Both A (Swing.Duo m)) (RowDirectory.build g.spec.D)
      (fun _ : Budget.TransferSet g.spec.D => RowDirectory.required g.spec.D) c (Budget.tally m) where
  run h y := read (c:=c) g v x fl frames hd u h y
  ok := (scan g v x fl frames hd u).ok
  same := (scan g v x fl frames hd u).same
@[macro_inline] def offer :
    FF (g.spec.D.stretch g.spec.r g.spec.f g.spec.j he g.spec.w) c (stretchW m) := by
  refine FF'.keep (both g v x plan old he switched hc) ?_
  refine FF'.bind (directory (c:=c) g v x fl frames hd u).play (b':=32768) ?_
  exact k
@[noinline,nospecialize] def run (h : K → ℕ) (y : Storage A K) :=
  (offer g v x fl frames hd u plan old he switched hc k).run h y

@[noinline,nospecialize] def includeAll :
    FF (g.spec.D.stretch g.spec.r g.spec.f g.spec.j he g.spec.w) c (stretchW m) where
  run h y := run g v x fl frames hd u plan old he switched hc k h y
  ok := (offer g v x fl frames hd u plan old he switched hc k).ok
  same := (offer g v x fl frames hd u plan old he switched hc k).same

end Package

@[macro_inline] def execute (v : Resident s) (x : Locked D.berth)
    (fl : Flags s.Y e.flight.changes) (frames : Scan.Frames m)
    (hd : Decoded D.H.draft frames) (u : Budget.Payment D.H)
    (plan : Blueprint f j c t)
    (old : Inspect.Files r.old c a)
    (he : s.delay + e.size ≤ j.block)
    (switched : Reader ((r.task f j he).switch w) c a)
    (hc : 16*a+2*t+65544 ≤ c)
    (k : ExtendRows r D f j c) :
    FF (D.stretch r f j he w) c (stretchW m) :=
  Guard.call (P:=fun g : Package A d m n p =>
    Resident g.s → Locked g.D.berth → Flags g.s.Y g.e.flight.changes →
    ∀ frames, Decoded g.D.H.draft frames →
    Budget.Payment g.D.H → Blueprint g.f g.j c t →
    Inspect.Files g.r.old c a → ∀ he : g.s.delay+g.e.size ≤ g.j.block,
    Reader ((g.r.task g.f g.j he).switch g.w) c a →
    16*a+2*t+65544 ≤ c → ExtendRows g.r g.D g.f g.j c →
    FF (g.D.stretch g.r g.f g.j he g.w) c (stretchW m))
    Package.includeAll ⟨f,j,s,e,D,r,w⟩ v x fl frames hd u plan old he switched hc k

end Main

end Handover
end Rank2.UniformForest.Interior