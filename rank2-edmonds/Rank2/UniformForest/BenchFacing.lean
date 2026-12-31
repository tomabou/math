import Rank2.UniformForest.BenchExport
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



structure Facing (D : Swing e) (q u : Thin.Choice (Fin p)) (l : Thin.Choice (Line m)) where
  arrival : Locked D.berth
  origin : Resident s
  payment : Budget.Payment D.H
  width : ℕ
  counted : width = e.size
  rows : MainIndex s l
  cols : SideIndex e q u
  pivots : Columns (pivot s l)

@[macro_inline] def release (v : Facing D q u l) (x : OnlineStrips.Ready g)
    (cloth : Wire) (hw : cloth = g.wire) :
    Bench (D.lane q u l g) where
  files := ⟨v.arrival.known,v.arrival.pin,v.origin.files.annex,v.origin.files.ledger⟩
  before := v.origin.origin.start
  banked := v.payment.plan.paid
  listed := v.payment.valid.paid
  depth := v.origin.depth + v.width
  held := congrArg₂ (·+·) v.origin.held v.counted
  rows := v.rows
  cols := v.cols
  column := v.pivots
  finalMap := Sum.elim (Sum.elim v.origin.finalMap q.2) u.2
  finalOK := by rw [v.origin.finalOK];rfl
  ready := x
  cloth := cloth
  clothOK := hw

abbrev closing (m a : ℕ) := loading (1+a+1)+1024*(m+1)+1

open OnlineStrips

@[macro_inline] def resolved (A : Wire) {r : Link A e d n} {w : Code A (Expansion.Columns m p)}
    {i : Code A (Supply e q u)} {y : Code A (Extended s.I (Line m) l)}
    {k : Code A (Cup.Pair n D.Z (pivot s l))}
    (v : Facing D q u l) (t : Baseline r w i c a)
    (hy : EC y c a) (hk : EC k c a) (x : Result A D.Z (pivot s l)) :
    GF (D.showLive (r.pull .fst) (.seq .fst w) (.seq .fst i) (.seq .fst y)
      (.seq .fst k) (OnlineStrips.resume x) .snd) Drafted.view c (closing m a) :=
  Result.largeWire A x fun cloth hw =>
    live (t.pull EC.fst) (EC.fst.seq hy) (EC.fst.seq hk) (EC.snd.mono le_rfl (by omega))
      (release v (Ready.restore x) cloth hw)

end Handover
end Rank2.UniformForest.Interior
