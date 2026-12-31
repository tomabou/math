import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Advance
import Rank2.OnlineBatch.BeginHistory

/-! Updating the control and history fields after a successful displacement.
A change of row panel alone reuses both history and pivot maps. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.ProgramEC
open Large Listing
variable {d m s q n k c : ℕ} {I J C U B : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype C] [Address C] [Listing C] [DecidableEq C]
    [Fintype U] [Address U] [Listing U] [DecidableEq U] [Numbered U]
    [Fintype B] [Address B] [Listing B] [DecidableEq B]
    {P : Trial.Program d m s q n I J C U B}

def snapshot (x : Frame m I J C U × Files m q J B) :=
  (x.1.logical,x.2.logical)

def flagged (x : Frame m I J C U × Files m q J B × Bool) :=
  (x.1.logical,x.2.1.logical,x.2.2)

@[macro_inline] def slide (e : ProgramEC P k) (L : Badge m C)
    (v : Frame m I J C U) (x : Files m q J B) (W : Finset (Fin m))
    (hc : k+overhead m I J C U B+1 ≤ c := by decide) :
    EF' (Trial.slide P L.logical v.logical x.logical W) snapshot c
      (2*fee C+2*fee U+5*fee B+370) := by
  let z := (e.advance L v W hc).left (Trial.History.Tape m s q I J B)
  let y := z.bind (out:=snapshot)
    (f:=fun a => ((Trial.History.readRoll P v.logical a x.logical).right
      (Trial.Control.Tape m s I J C U)).map (a,·))
    (fun a => ((e.readRoll (c:=c) v a x (by omega)).right _).map
      (out:=snapshot) (f:=(a.logical,·)) (fun b => (a,b)) (fun _ => rfl))
  exact (y.right (Trial.Kit d m I J)).mono le_rfl (by omega)

@[macro_inline] def dispatchRaw (e : ProgramEC P k) (L : Badge m C)
    (v : Frame m I J C U) (x : Files m q J B) (o : Option (Finset (Fin m)))
    (hc : k+overhead m I J C U B+1 ≤ c := by decide) :
    EF' (Trial.dispatch P L.logical v.logical x.logical o) flagged c
      (2*fee C+2*fee U+5*fee B+371) := by
  cases o with
  | none =>
    rw [Trial.dispatch]
    exact (EF'.ret (view:=flagged) (v,x,false)).mono le_rfl (by omega)
  | some W =>
    rw [Trial.dispatch]
    let t := (e.slide L v x W hc).map (out:=flagged)
      (f:=fun u => (u.1,u.2,true)) (fun u => (u.1,u.2,true)) (fun _ => rfl)
    exact t.mono le_rfl (by omega)

set_option maxHeartbeats 210000 in
@[noinline, nospecialize] def dispatchExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (L : Badge m C)
    (v : Frame m I J C U) (x : Files m q J B) (o : Option (Finset (Fin m)))
    (hc : k+overhead m I J C U B+1 ≤ c)
    (height : K → ℕ) (data : Storage (Trial.Desk d m s q I J C U B) K) :=
  (dispatchRaw e L v x o hc).run height data

@[noinline, nospecialize] def dispatchJob (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (L : Badge m C)
    (v : Frame m I J C U) (x : Files m q J B) (o : Option (Finset (Fin m)))
    (hc : k+overhead m I J C U B+1 ≤ c) :
    EF' (Trial.dispatch guarded.spec L.logical v.logical x.logical o) flagged c
      (2*fee C+2*fee U+5*fee B+371) :=
  { run := fun height data => dispatchExec guarded e L v x o hc height data
    ok := (dispatchRaw e L v x o hc).ok
    same := (dispatchRaw e L v x o hc).same }

@[macro_inline] def dispatch (e : ProgramEC P k) (L : Badge m C)
    (v : Frame m I J C U) (x : Files m q J B) (o : Option (Finset (Fin m)))
    (hc : k+overhead m I J C U B+1 ≤ c := by decide) :
    EF' (Trial.dispatch P L.logical v.logical x.logical o) flagged c
      (2*fee C+2*fee U+5*fee B+371) :=
  Guard.call (P:=fun g : Trial.Program d m s q n I J C U B =>
      ProgramEC g k → EF' (Trial.dispatch g L.logical v.logical x.logical o) flagged c
      (2*fee C+2*fee U+5*fee B+371))
    (fun g e => dispatchJob g e L v x o hc)
    (P) e

@[macro_inline] def refreshRaw (e : ProgramEC P k) (v : Frame m I J C U) (i : Fin n)
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EF' (Trial.refresh P v.logical i) Frame.logical c (6*fee U+8*fee I+110) := by
  let t := (e.restart v i hc).fixed (W:=Trial.Desk d m s q I J C U B)
    (f:=.pair (.seq .fst (.seq .fst (.seq .fst .fst))) (.seq .snd .fst))
    (g:=.pair (.seq .fst .fst) (.pair .snd (.seq .fst (.seq .snd .snd))))
    (b:=11) (d:=11) (by emit_ec) (by emit_ec)
  exact t.mono le_rfl (by omega)

set_option maxHeartbeats 210000 in
@[noinline, nospecialize] def refreshExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (v : Frame m I J C U) (i : Fin n)
    (hc : k+overhead m I J C U B ≤ c)
    (height : K → ℕ) (data : Storage (Trial.Desk d m s q I J C U B) K) :=
  (refreshRaw e v i hc).run height data

@[noinline, nospecialize] def refreshJob (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (v : Frame m I J C U) (i : Fin n)
    (hc : k+overhead m I J C U B ≤ c) :
    EF' (Trial.refresh guarded.spec v.logical i) Frame.logical c (6*fee U+8*fee I+110) :=
  { run := fun height data => refreshExec guarded e v i hc height data
    ok := (refreshRaw e v i hc).ok
    same := (refreshRaw e v i hc).same }

@[macro_inline] def refresh (e : ProgramEC P k) (v : Frame m I J C U) (i : Fin n)
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EF' (Trial.refresh P v.logical i) Frame.logical c (6*fee U+8*fee I+110) :=
  Guard.call (P:=fun g : Trial.Program d m s q n I J C U B =>
      ProgramEC g k → EF' (Trial.refresh g v.logical i) Frame.logical c (6*fee U+8*fee I+110))
    (fun g e => refreshJob g e v i hc)
    (P) e

end Rank2.Online.Batch.ProgramEC
