import FastLDMI.Execution.Steps.Records

/-!
# Updating a scan record after the ledger loop

A record is assembled by grouped writes. Opening the groups and taking a
view as the eight fields of a state does not copy the arrays.
-/

open LDMI
namespace FastLDMI.Steps.ActiveRow
open Scan Scan.State Spoke

variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {D : Data V K} {M : Model D} {s : State V K} {i j : V} {a : Ledger V}
    {l r : List V} {d : Axis V}

def install (s : State V K) (i : V) (c : K) (x : Ledger V) : Evaluation (State V K) :=
  Evaluation.call <|
    (Evaluation.mk s.tag [.load]).compose fun t =>
    (Evaluation.mk s.kind [.load]).compose fun k =>
    (Evaluation.mk (t i) [.load,.load,.fetch]).compose fun b =>
    (Evaluation.mk (s.last+1) [.load,.literal,.index]).compose fun n =>
    (Evaluation.mk (Function.update s.stamp i n) [.load,.load,.load,.store]).compose fun u =>
    (Evaluation.mk (Function.update s.side i b) [.load,.load,.load,.store]).compose fun v =>
    (Evaluation.mk (Function.update s.coeff i c) [.load,.load,.load,.store]).compose fun w =>
    (Evaluation.mk x.1 [.load,.load]).compose fun a =>
    (Evaluation.mk x.2 [.load,.load]).compose fun y =>
    (Evaluation.mk ((t,k),(u,v)) [.load,.load,.store,.store]).compose fun z =>
    (Evaluation.mk ((w,a),(y,n)) [.load,.load,.store,.store]).compose fun m =>
    ⟨⟨z.1.1,z.1.2,z.2.1,z.2.2,m.1.1,m.1.2,m.2.1,m.2.2⟩,[.load]⟩

omit [Fintype V] [Field K] [DecidableEq K] in
theorem install_ok (s : State V K) (i : V) (c : K) (x : Ledger V) :
    Matches (install (skeleton s) i c x) (Tick.pulse (patch s i c x)) := ⟨rfl,rfl⟩

def commitRows (d : Axis V) (D : Data V K) (s : State V K) (i : V) (c : K) (l : List V) :=
  (changeRows d D s i l).compose (install (skeleton s) i c)

theorem commitRows_ok (d : Axis V) (w : s.Valid M) (q : s.waits D i) (n : l.Nodup) (c : K) :
    Matches (commitRows d D s i c l) (save d D s i c l) := by
  unfold commitRows save
  exact Matches.thenDo (changeRows_ok d w q n) (install_ok s i c _)

end FastLDMI.Steps.ActiveRow
