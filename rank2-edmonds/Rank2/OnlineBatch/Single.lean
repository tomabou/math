import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Rebuild
import Rank2.OnlineBatch.Seeds
import Rank2.OnlineBatch.Cycle

/-! Executable trial for one supplied labeling. The row panel count and
history length are physical natural numbers, valid even on failed branches. -/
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

@[macro_inline] def buildRaw (e : ProgramEC P k) (L : Badge m C) (i : Fin n)
    (hc : k+overhead m I J C U B+fee C+2*fee B+6 ≤ c := by decide) :
    EF' (Trial.build P L.logical i) snapshot c
      (4*fee C+3*fee U+8*fee I+7*fee B+2*fee J+370) := by
  let y := (e.beginControl (c:=c) L i (by omega)).left (Trial.History.Source m I J)
  let t := y.bind (out:=snapshot)
    (f:=fun v => ((Trial.History.beginAt P v).right (Trial.Control.Tape m s I J C U)).map (v,·))
    (fun v => ((e.beginHistory (c:=c) v (by omega)).right _).map (out:=snapshot)
      (f:=(v.logical,·)) (fun x => (v,x)) (fun _ => rfl))
  unfold overhead at hc
  exact ((t.right (Trial.Kit d m I J)).pre (prepare (by omega))).mono le_rfl (by omega)

set_option maxHeartbeats 210000 in
@[noinline, nospecialize] def buildExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (L : Badge m C) (i : Fin n)
    (hc : k+overhead m I J C U B+fee C+2*fee B+6 ≤ c)
    (height : K → ℕ) (data : Storage (Trial.Input d m I J) K) :=
  (buildRaw e L i hc).run height data

@[noinline, nospecialize] def buildJob (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (L : Badge m C) (i : Fin n)
    (hc : k+overhead m I J C U B+fee C+2*fee B+6 ≤ c) :
    EF' (Trial.build guarded.spec L.logical i) snapshot c
      (4*fee C+3*fee U+8*fee I+7*fee B+2*fee J+370) :=
  { run := fun height data => buildExec guarded e L i hc height data
    ok := (buildRaw e L i hc).ok
    same := (buildRaw e L i hc).same }

@[macro_inline] def build (e : ProgramEC P k) (L : Badge m C) (i : Fin n)
    (hc : k+overhead m I J C U B+fee C+2*fee B+6 ≤ c := by decide) :
    EF' (Trial.build P L.logical i) snapshot c
      (4*fee C+3*fee U+8*fee I+7*fee B+2*fee J+370) :=
  Guard.call (P:=fun g : Trial.Program d m s q n I J C U B =>
      ProgramEC g k → EF' (Trial.build g L.logical i) snapshot c
      (4*fee C+3*fee U+8*fee I+7*fee B+2*fee J+370))
    (fun g e => buildJob g e L i hc)
    (P) e

variable [Numbered B]

@[macro_inline] def solveRaw (e : ProgramEC P k) (L : Badge m C) (hn : 0<n)
    (hc : k+overhead m I J C U B+fee C+2*fee B+6 ≤ c := by decide) :
    EF (Trial.solve P L.logical hn) c
      (4*fee C+3*fee U+8*fee I+7*fee B+2*fee J+377) := by
  let i : Fin n := ⟨0,hn⟩
  let t := (e.build L i hc).bind (out:=id)
    (f:=fun y => Trial.loop P L.logical (P.steps+n) i 0 y.1 y.2) (b:=6)
    (fun y => by
      rw [← e.steps_eq]
      exact e.runTrial L (e.steps+n) i 0 y.1 y.2 (by omega))
  exact t.mono le_rfl (by omega)

set_option maxHeartbeats 210000 in
@[noinline, nospecialize] def solveExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (L : Badge m C) (hn : 0<n)
    (hc : k+overhead m I J C U B+fee C+2*fee B+6 ≤ c)
    (height : K → ℕ) (data : Storage (Trial.Input d m I J) K) :=
  (solveRaw e L hn hc).run height data

@[noinline, nospecialize] def solveJob (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (L : Badge m C) (hn : 0<n)
    (hc : k+overhead m I J C U B+fee C+2*fee B+6 ≤ c) :
    EF (Trial.solve guarded.spec L.logical hn) c
      (4*fee C+3*fee U+8*fee I+7*fee B+2*fee J+377) :=
  { run := fun height data => solveExec guarded e L hn hc height data
    ok := (solveRaw e L hn hc).ok
    same := (solveRaw e L hn hc).same }

@[macro_inline] def solve (e : ProgramEC P k) (L : Badge m C) (hn : 0<n)
    (hc : k+overhead m I J C U B+fee C+2*fee B+6 ≤ c := by decide) :
    EF (Trial.solve P L.logical hn) c
      (4*fee C+3*fee U+8*fee I+7*fee B+2*fee J+377) :=
  Guard.call (P:=fun g : Trial.Program d m s q n I J C U B =>
      ProgramEC g k → EF (Trial.solve g L.logical hn) c
      (4*fee C+3*fee U+8*fee I+7*fee B+2*fee J+377))
    (fun g e => solveJob g e L hn hc)
    (P) e

end Rank2.Online.Batch.ProgramEC
