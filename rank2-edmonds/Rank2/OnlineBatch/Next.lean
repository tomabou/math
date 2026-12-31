import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Rebuild
import Rank2.OnlineBatch.Response

/-! One complete trial transition, selecting exactly one branch from the
search result and updating that branch's cached data. -/
set_option autoImplicit false
set_option maxRecDepth 16000
namespace Rank2.Online.Batch.ProgramEC
open Large Listing
variable {d m s q n k c : ℕ} {I J C U B : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype C] [Address C] [Listing C] [DecidableEq C]
    [Fintype U] [Address U] [Listing U] [DecidableEq U] [Numbered U]
    [Fintype B] [Address B] [Listing B] [DecidableEq B]
    {P : Trial.Program d m s q n I J C U B}

variable [Numbered B]

@[macro_inline] def inspect (e : ProgramEC P k)
    (v : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EF' (Trial.inspect P v.logical x.logical) finding c
      (3*fee C+6*fee U+fee J+830) := by
  let y := (e.perform v x hc).pre (EC.arg.pair (e.observe v hc))
  let t := y.bind (out:=finding)
    (f:=fun r => (Trial.respond P v.logical r.2).map (r.1,·))
    (fun r => (e.respond v r.2 hc).map (out:=finding)
      (f:=(r.1.logical,·)) (fun a => (r.1,a)) (fun _ => rfl))
  exact t.mono le_rfl (by omega)

@[macro_inline] def transitionRaw (e : ProgramEC P k) (L : Badge m C)
    (v : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B+1 ≤ c := by decide) :
    EF' (Trial.transition P L.logical v.logical x.logical) flagged c
      (5*fee C+8*fee U+fee J+5*fee B+1202) := by
  let y := e.inspect (c:=c) v x (by omega)
  let t := y.bind (out:=flagged) (f:=fun r => Trial.dispatch P L.logical v.logical r.1 r.2)
    (fun r => e.dispatch L v r.1 r.2 hc)
  exact t.mono le_rfl (by omega)

set_option maxHeartbeats 210000 in
@[noinline, nospecialize] def transitionExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (L : Badge m C)
    (v : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B+1 ≤ c)
    (height : K → ℕ) (data : Storage (Trial.Desk d m s q I J C U B) K) :=
  (transitionRaw e L v x hc).run height data

@[noinline, nospecialize] def transitionJob (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (L : Badge m C)
    (v : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B+1 ≤ c) :
    EF' (Trial.transition guarded.spec L.logical v.logical x.logical) flagged c
      (5*fee C+8*fee U+fee J+5*fee B+1202) :=
  { run := fun height data => transitionExec guarded e L v x hc height data
    ok := (transitionRaw e L v x hc).ok
    same := (transitionRaw e L v x hc).same }

@[macro_inline] def transition (e : ProgramEC P k) (L : Badge m C)
    (v : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B+1 ≤ c := by decide) :
    EF' (Trial.transition P L.logical v.logical x.logical) flagged c
      (5*fee C+8*fee U+fee J+5*fee B+1202) :=
  Guard.call (P:=fun g : Trial.Program d m s q n I J C U B =>
      ProgramEC g k → EF' (Trial.transition g L.logical v.logical x.logical) flagged c
      (5*fee C+8*fee U+fee J+5*fee B+1202))
    (fun g e => transitionJob g e L v x hc)
    (P) e

end Rank2.Online.Batch.ProgramEC
