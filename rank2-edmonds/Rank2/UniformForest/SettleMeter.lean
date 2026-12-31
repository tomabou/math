import Rank2.UniformForest.SettleMove
import Rank2.OnlineMeter.Final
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
    (g₀ : Guard (Lane m p)) (x₀ : Movement g₀.spec)
    (v : OnlinePost.Trip x₀.view) (plan : Blueprint F.spec J.spec c t)
    (he : g₀.spec.delay+x₀.view.size ≤ J.spec.block)
    (q u : Thin.Choice (Fin p)) (z : Guard (Ending A x₀.view d n q u))
    (info : Conditions F.spec J.spec he z.spec (start c t) (argument t))
    (next : Locked z.spec.D.berth)
    (hn : minimum c t m ≤ N)
    (closure : FF (z.spec.D.stretch z.spec.ref F.spec J.spec he z.spec.w)
      (start c t) (Main.stretchW m))


abbrev resetCost (t : ℕ) := 2*argument t+(argument t+6+t+1)+argument t+5+1
abbrev sumCost (m t : ℕ) :=
  OnlineMeter.allowance m+1+(proceedCost m t+resetCost t)+1

theorem raiseBudget (c t : ℕ) : c ≤ start c t := by unfold start; omega

@[macro_inline] def excess :
    GF (.send (V:=Scene.wire (m:=m) (p:=p) d n) (.reset z.spec.D.berth)
      (repack z.spec.ref (dense F.spec J.spec z.spec.ref ((Nat.le_add_right _ _).trans he)) z.spec.w))
      viewScene (start c t) (resetCost t) := by
  let a : OnlinePost.Files z.spec.ref (start c t) (argument t) := ⟨info.old,info.parcel⟩
  let o := a.dense v (OnlineLoop.adjustPlan F J plan (raiseBudget c t)) ((Nat.le_add_right _ _).trans he)
  exact sendAt (d:=d) (n:=n) (.inl info.berth)
    (congrArg Scene.reset info.berthOK) (a.repack o info.point)

@[macro_inline] def count :
    Marks (A:=A) (Meter.budget z.spec.D J.spec.block) id c (OnlineMeter.allowance m) := by
  rw [← plan.hblock]
  exact OnlineMeter.budget z.spec.D v.crew.files.known.layout next.known.layout v.changed
    v.crew.origin.spent v.size plan.block v.crew.origin.count v.acquired
    (plan.hblock.trans_le J.spec.terms.bound)

@[macro_inline] def choose :
    GF (z.spec.ref.settle F.spec J.spec he z.spec.D z.spec.w z.spec.supply)
      viewScene N (sumCost m t) := by
  have hh : start c t ≤ N := by unfold minimum at hn;unfold start;omega
  unfold Link.settle
  refine GF.bind (b':=proceedCost m t+resetCost t)
    ((count F J g₀ x₀ v plan q u z next).play.mono (show c ≤ N by unfold start at hh;omega) le_rfl) ?_
  intro k
  cases k with
  | some k => exact (move F J g₀ x₀ v plan he q u z info next hn closure k).mono le_rfl (Nat.le_add_right ..)
  | none => exact (excess F J g₀ x₀ v plan he q u z info).mono hh (Nat.le_add_left ..)

@[noinline,nospecialize] def onBranch (h : K → ℕ) (a : Storage A K) :=
  (choose F J g₀ x₀ v plan he q u z info next hn closure).run h a

@[noinline,nospecialize] def combined :
    GF (z.spec.ref.settle F.spec J.spec he z.spec.D z.spec.w z.spec.supply)
      viewScene N (sumCost m t) where
  run h a := onBranch F J g₀ x₀ v plan he q u z info next hn closure h a
  ok := (choose F J g₀ x₀ v plan he q u z info next hn closure).ok
  same := (choose F J g₀ x₀ v plan he q u z info next hn closure).same

end Settle

end Handover
end Rank2.UniformForest.Interior

