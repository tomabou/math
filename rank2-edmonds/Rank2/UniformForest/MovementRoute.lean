import Rank2.UniformForest.MovementInvoke
import Rank2.UniformForest.MovementReply
import Rank2.UniformForest.Pins
import Rank2.UniformForest.InteriorSurvey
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

open OnlineAssets OnlineSecant
namespace Movement

variable {N : ℕ} {o : Report s.Y}

abbrev ride (m t a : ℕ) := Binder.fare m t a (Rates.fuel m) (tests m)
abbrev routeFee (m t a : ℕ) := ride m t a + Protect.stageW m + 1

@[macro_inline] def route (v : Protect.Files s)
    (program : Program X c t)
    (e : EC r₀.grid c a) (x : OnlinePile.Accessor (r₀.depot M) c a)
    (u : Fin m → Fin 2) (demand : Lists v.known.layout o)
    (hb : Budget c (a+64+2+2+4) (Rates.fuel m) (Rates.fuel m) N) :
    FF' (Visit.travel o.view s.berth.pins X.hd r₀.grid (r₀.depot M) X.jobs X.engine
      (Rates.fuel m) (tests m) (s.guards u)) (Ticket.view A) N (routeFee m t a) := by
  have h := Protect.stage_ok (z:=u) v
  have hn : 0 < Rates.fuel m := Nat.zero_lt_succ _
  have hm := hb.localFee
  refine FF'.charge _ ⟨h.work,Nat.eq_zero_of_le_zero h.peak⟩ ?_
  refine FF'.relabel (Binder.committed
    (A:=A) ⟨r₀.grid,r₀.depot M,s.Y,s.berth.pins,X.jobs⟩ X.engine X.hd hn
    (by unfold Rates.fuel at hm;omega) hb
    program.jobs e x v.known.layout o demand v.pin program.engine (Protect.stage v u).val) ?_
  rw [h.val]

def live (d : Sheet m) := fill fun i => Run.step (d.read i).owner.isSome 8

theorem live_ok (l : Layout Y) :
    Post (live l.physical) (fillW m 8) 0 (fun d => ∀ v, d.get v=Y.forest.active v) := by
  exact fill_ok (f:=fun i => Run.step (l.physical.read i).owner.isSome 8)
    (P:=fun i x => x=Y.forest.active i) (fun i => ⟨l.valid.live i,le_rfl,le_rfl⟩)

abbrev departFee (m t a : ℕ) :=
  ((m*2+1+1)+(routeFee m t a + due m + 1)+1) + fillW m 8 + 1

@[macro_inline] def depart (v : Protect.Files s)
    (program : Program X c t)
    (e : EC r₀.grid c a) (x : OnlinePile.Accessor (r₀.depot M) c a)
    (demand : Lists v.known.layout o)
    (hb : Budget c (a+64+2+2+4) (Rates.fuel m) (Rates.fuel m) N) :
    FF' (Departure.depart j X r₀ M o.view) view N (departFee m t a) := by
  have hd := live_ok v.known.layout
  have hc := hb.stages
  refine FF'.charge _ ⟨hd.work,Nat.eq_zero_of_le_zero hd.peak⟩ ?_
  refine ((x.base.anchors _ Board.live hd.val).play.mono (by omega) le_rfl).bind ?_
  intro i
  refine (route v program e x i.get demand hb).bind ?_
  intro k
  exact reply v i.get k A (by omega)

end Movement
end Rank2.UniformForest.Interior
