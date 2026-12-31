import Rank2.UniformForest.MainPair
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


structure Package (A : Wire) (d m n p : ℕ) where
  f : Rates
  j : Design m n p
  s : Lane m p
  e : Departure s
  D : Swing e
  r : Link A e d n
  w : Code A (Expansion.Columns m p)

abbrev ExtendRows (r : Link A e d n) (D : Swing e) (f : Rates) (j : Design m n p)
    (c : ℕ) :=
  Budget.TransferSet D → FF ((RowDirectory.required D).extend (r.pull .fst)
    f j (Code.snd (A:=A) (B:=Swing.Duo m))) c 32768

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

@[noinline,nospecialize] def runPair (h : K → ℕ) (y : Storage A K) :=
  (compare (r:=g.spec.r) plan v x old he switched ((show 16*a+2*t+65536 ≤ 16*a+2*t+65544 by omega).trans hc)).run h y

@[noinline,nospecialize] def both :
    EC (Swing.compare g.spec.D g.spec.r g.spec.f g.spec.j he g.spec.w) c (pairW m) where
  run h y := runPair g v x plan old he switched hc h y
  ok := (compare (r:=g.spec.r) plan v x old he switched ((show 16*a+2*t+65536 ≤ 16*a+2*t+65544 by omega).trans hc)).ok
  same := (compare (r:=g.spec.r) plan v x old he switched ((show 16*a+2*t+65536 ≤ 16*a+2*t+65544 by omega).trans hc)).same

end Package

end Main

end Handover
end Rank2.UniformForest.Interior
