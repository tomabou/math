import Rank2.UniformForest.BenchExport
import Rank2.UniformForest.InspectSource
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


abbrev pairW (m : ℕ) := (2*OnlineLocal.price m+20)+(2*OnlineLocal.price m+20)+1

@[macro_inline] def compare (plan : Blueprint f j c t) (v : Resident s)
    (x : Locked D.berth) (old : Inspect.Files r.old c a)
    (he : s.delay + e.size ≤ j.block)
    (switched : Reader ((r.task f j he).switch w) c a)
    (hc : 16*a+2*t+65536 ≤ c) :
    EC (Swing.compare D r f j he w) c (pairW m) := by
  let o := OnlineCache.service plan v.depth v.held (show s.delay ≤ j.block by omega)
  exact (Navigation.forecast v.files.known.layout.valid
    (old.base o (by unfold Inspect.Files.size;omega)) (by unfold Inspect.Files.size;omega)).pair
    (Navigation.forecast x.known.layout.valid switched (by omega))

abbrev stretchW (m : ℕ) := 1+pairW m+1+(Budget.tally m+1+32768+1)+1

@[macro_inline] def stretch (v : Resident s) (x : Locked D.berth)
    (flags : Flags s.Y e.flight.changes) (frames : Scan.Frames m)
    (hd : Decoded D.H.draft frames) (u : Budget.Payment D.H)
    (plan : Blueprint f j c t)
    (old : Inspect.Files r.old c a)
    (he : s.delay + e.size ≤ j.block)
    (switched : Reader ((r.task f j he).switch w) c a)
    (hc : 16*a+2*t+65544 ≤ c)
    (k : ∀ _ : Budget.TransferSet D, FF ((RowDirectory.required D).extend (r.pull .fst)
      f j (Code.snd (A:=A) (B:=Swing.Duo m))) c 32768) :
    FF (D.stretch r f j he w) c (stretchW m) := by
  let t := Budget.build (A:=Both A (Swing.Duo m)) (D:=D) (c:=c)
    v.files.known.layout x.known.layout flags frames hd u
  refine FF'.keep (compare plan v x old he switched (by omega)) ?_
  refine FF'.bind t.play (b':=32768) ?_
  exact k

end Main

end Handover
end Rank2.UniformForest.Interior
