import FastLDMI.Execution.Steps.Patch

/-! The search visits the list in order. Upon deciding to commit, it
selects one of two address lists using the calculated factor. -/

open LDMI
namespace FastLDMI.Steps.ActiveRow
open Scan Scan.State Spoke

variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {D : Data V K} {M : Model D} {s : State V K} {i j : V} {a : Ledger V}
    {l r : List V} {d : Axis V}

noncomputable def compareAll (d : Axis V) (D : Data V K) (s : State V K) (i : V) (r : List V) :=
  (runScan (testOne d K) (((D,s),i),none,none)).call.compose fun z =>
    iterate (fun u j => (runScan (testOne d K) (((D,s),i),u,some j)).call) z r

theorem compareAll_ok (d : Axis V) (D : Data V K) (s : State V K) (i : V) (r : List V) :
    Matches (compareAll d D s i r) (look d D s i r) := by
  unfold compareAll look
  refine Matches.thenDo (tick_exact _ _) ?_
  exact iterate_ok (fun _ _ => tick_exact _ _) _ _

def isZero (x : K) : Evaluation Bool :=
  ⟨decide (x = 0),[.jump,.load,.zero]⟩

theorem isZero_ok (x : K) : Matches (isZero x) (Tick.pulse (Pulse.fzero x)) := ⟨rfl,rfl⟩

def record (d : Axis V) (r : List V) (D : Data V K) (s : State V K)
    (i : V) (c : K) (b : Bool) :=
  (isZero c).compose fun z =>
    guard b
      (fun _ => (commitRows d D s i c r).compose fun y => pack y true)
      (fun _ => guard z
        (fun _ => (commitRows d D s i c r).compose fun y => pack y false)
        (fun _ => (commitRows d D s i c d.indices).compose fun y => pack y true))

theorem record_ok (d : Axis V) (w : s.Valid M) (q : s.waits D i) (n : r.Nodup) (c : K) (b : Bool) :
    Matches (record d r D s i c b) (book d r D s i c b) := by
  unfold record book
  refine Matches.thenDo (isZero_ok _) (select ?_ ?_)
  · intro _
    exact Matches.thenDo (commitRows_ok d w q n c) (pack_ok _ _)
  intro _
  refine select ?_ ?_
  · intro _
    exact Matches.thenDo (commitRows_ok d w q n c) (pack_ok _ _)
  intro _
  exact Matches.thenDo (commitRows_ok d w q d.nodup c) (pack_ok _ _)

def confirmRow (d : Axis V) (r : List V) (D : Data V K) (s : State V K) (i : V) (b : Bool) :=
  (runScan (factor d K) ((D,s),i)).call.compose fun c => record d r D s i c b

theorem confirmRow_ok (d : Axis V) (w : s.Valid M) (q : s.waits D i) (n : r.Nodup) (b : Bool) :
    Matches (confirmRow d r D s i b) (confirm d r D s i b) := by
  unfold confirmRow confirm
  exact Matches.thenDo (tick_exact _ _) (record_ok d w q n _ b)

end FastLDMI.Steps.ActiveRow
