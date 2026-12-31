import Rank2.OnlineRetry.History

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRetry
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant Forest.Retry UniformForest
open OnlineAssets OnlinePack OnlineSecant UniformForest.Queue
open UniformDense (Post fill fill_ok)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
    {Y : Memory m p} {D : Depot A m (Channel p) Unit}
    {W : Support m} {L : Layout Y} {o : Ref Y}


variable {f : Log m} {x : Frame m} {X : Code A (Point m)}
   {z : History Y k} {q : Desk A m (Channel p) Unit (count (node Y f s z.view.scope).area)}

open Travel (Rules)

def scripts (e : Extra m) (l : Rules m p) : Run (Rules m p) :=
  let r := each (fun i => Signal.rule (T:=Unit) (J:=Channel p) Board.live i.2) 524288 e
  let t := prepend r.val l
  .step t.val (r.work+t.work+32)

theorem scripts_ok (z : History Y k) {l : Rules m p} (hl : l.length ≤ 2*u) :
    Post (scripts z.data.extra l) (524320*(k*m)+16*u+64) 0
      (· = z.view.rules Board.live l) := by
  refine ⟨?_,?_,le_rfl⟩
  · simp only [scripts,Run.step,(prepend_ok _ _).1,(each_ok _ _ _).1,
      z.data.valid,List.map_map]
    rfl
  simp only [scripts,Run.step,(prepend_ok _ _).2,(each_ok _ _ _).2]
  have := z.bound
  omega

abbrev costOf (m k t u : ℕ) := 600000*(m+1+k*m)+16*u+4*t

@[macro_inline] def sendMore (F : Runner E c) (g : EC Z c t) (y : EC X c t)
    (z : History Y k) (h : Target Y f s z.view.scope x)
    {q : Desk A m (Channel p) Unit (count (node Y f s z.view.scope).area)}
    (e : Station q c t) (l : Rules m p) (u : ℕ) (hl : l.length ≤ 2*u)
    (hc : 4200+4*t ≤ c) (a : Answers m) :
    FF' (A:=Both A (Point m)) (Flow.send (V:=fun _ : Retry.Deck m Y.nodes => Point m)
        (z.view.add (grouped Y f s) (signals (location Y f s) a))
        (Desk.blend E (.seq .fst Z) (node Y f s z.view.scope).area u (q.pull .fst)
          (z.view.rules Board.live l) (ruleList Board.live (signals (location Y f s) a))
          (.seq .fst X) .snd))
      (History.view (k:=k+1) (Y:=Y)) (c+1) (costOf m k t u) := by
  have hu := scripts_ok z hl
  have ht := rules_ok h (Board.live (p:=p)) Unit a
  have hr := remembered z a h
  let b := (e.before (Point m)).mixAt h.road (EC.fst.seq g) F u
    (scripts z.data.extra l).val (rules x (Board.live (p:=p)) Unit a).val
    (EC.fst.seq y) EC.snd (by omega)
  refine (FF'.charge _ (b:=_) ⟨hu.work,Nat.eq_zero_of_le_zero hu.peak⟩
    (FF'.charge _ (b:=_) ⟨ht.work,Nat.eq_zero_of_le_zero ht.peak⟩
    (FF'.charge _ (b:=_) ⟨hr.work,Nat.eq_zero_of_le_zero hr.peak⟩
      (FF'.send (view:=History.view (Y:=Y)) (V:=fun _ => Point m)
        (remember z a h).val b)))).relabel ?_ |>.pad (by unfold costOf;omega)
  rw [hu.val,ht.val,hr.val]

end Rank2.OnlineRetry

