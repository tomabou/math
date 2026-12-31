import Rank2.UniformForest.SettleWidth
import Rank2.OnlineLoop.Pass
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
set_option maxHeartbeats 860000
set_option maxRecDepth 15000


namespace Settle

variable (F : Guard Rates) (J : Guard (Design m n p))
    (v : OnlinePost.Trip e) (plan : Blueprint F.spec J.spec c t)
    (he : s.delay+e.size ≤ J.spec.block)
    (q u : Thin.Choice (Fin p)) (z : Guard (Ending A e d n q u))
    (info : Conditions F.spec J.spec he z.spec (start c t) (argument t))
    (next : Locked z.spec.D.berth)
    (hn : minimum c t m ≤ N)



@[macro_inline] def again (l : Thin.Choice (Line m)) :
    GF (z.spec.D.refresh (l:=l) (z.spec.ref.pull .fst) F.spec J.spec he
      (.seq .fst z.spec.w) (.seq .fst z.spec.supply) .snd)
      Drafted.view N (budget m (1+argument t+1) t) := by
  have hs : start c t ≤ adjusted c t m := Nat.le_add_right ..
  let old := Baseline.mk (r:=z.spec.ref) info.old info.parcel info.point info.supply
  let a := (old.mono hs le_rfl).pull (EC.fst (B:=Extended s.I (Line m) l))
  let A₀ := Both A (.table (SpaceIndex s l) (.table (Line m) .field))
  refine Guard.call (P:=fun x : Change A₀ d m n p q u l =>
    Resident x.s → Locked x.D.berth → Budget.Payment x.D.H →
    ∀ off, off=x.e.size → Baseline x.r x.w x.i (adjusted c t m) (1+argument t+1) →
    EC x.y (adjusted c t m) (1+argument t+1) →
    Blueprint F.spec J.spec (adjusted c t m) t →
    ∀ he : x.s.delay+x.e.size ≤ J.spec.block,
      tuning t (1+argument t+1) + 2*levels m ≤ adjusted c t m →
      4096 ≤ adjusted c t m → fuel m (adjusted c t m) ≤ N →
    GF (x.D.refresh x.r F.spec J.spec he x.w x.i x.y)
      Drafted.view N (budget m (1+argument t+1) t))
      (Change.compiled q u l F J)
      ⟨s,e,z.spec.D,z.spec.ref.pull .fst,.seq .fst z.spec.w,.seq .fst z.spec.supply,.snd⟩
      v.crew next info.paid v.size v.acquired a
      (EC.snd.mono le_rfl (by omega)) (OnlineLoop.adjustPlan F J plan ?_) he ?_ ?_ (adequate hn)
  all_goals simp only [adjusted,start,tuning,argument]; omega

@[macro_inline] def resumeNow
    (closure : FF (z.spec.D.stretch z.spec.ref F.spec J.spec he z.spec.w)
      (start c t) (Main.stretchW m)) (counter : ℕ) :
    GF ((z.spec.D.resume z.spec.ref F.spec J.spec he z.spec.w z.spec.supply).bind
      (Link.counter counter)) viewScene N (proceedCost m t) := by
  have hh : start c t ≤ N := by unfold start; unfold minimum at hn;omega
  refine GF.follow (b:=1+Main.stretchW m+2+budget m (1+argument t+1) t+1) (b':=allot m)
    (view:=Drafted.view) (GF.bind (b':=budget m (1+argument t+1) t) ((closure.mono hh le_rfl).retain) ?_) ?_
  · exact fun l => again F J v plan he q u z info next hn l
  · exact fun x => shorten d n counter x (by unfold start at hh;omega)

end Settle

end Handover
end Rank2.UniformForest.Interior
