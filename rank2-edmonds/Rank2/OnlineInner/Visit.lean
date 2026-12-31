import Rank2.OnlineInner.Partition
import Rank2.OnlineInner.Atoms

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut
variable {m d k L c a b : ℕ} {A B : Wire}


def shapeEC (d m : ℕ) (i : Fin (m+1)) : EC (shape (m:=m) d i) permit 0 := by
  emit_ec

@[macro_inline] def subEC {q : Atom d k} (e : EC q c a) (hk : k ≤ m) (hc : permit ≤ c) :
    EC (subcall q hk) c (a+96) := by
  have l := (lowEC d hk).mono hc le_rfl
  have r := (scatterBack d hk).mono hc le_rfl
  exact ((l.seq e).keep ((EC.snd.seq EC.fst).pair r)).up (by omega)

@[macro_inline] def dispatchEC {q : Pool d m}
    (e : ∀ k h, EC (q k h) c a) (hc : a+2097152 ≤ c) :
    EC (dispatch q) c 8 := by
  have hs : permit ≤ c := by unfold permit;omega
  unfold dispatch
  exact EC.scan (fun i => (shapeEC d m i).mono hs le_rfl)
    (fun i => subEC (e i.val _) _ hs) (fun _ => (emptyEC m).mono hs le_rfl)
    (by omega)

@[noinline,nospecialize] def guardedDispatch (q : Guard (Pool d m))
    (e : ∀ k h, EC (q.spec k h) c a) (hc : a+2097152 ≤ c) :
    EC (dispatch q.spec) c 8 := dispatchEC e hc

@[macro_inline] def leafEC {q : Pool d m} (e : ∀ k h, EC (q k h) c a)
    (o x : Fin m) (hc : a+2097152 ≤ c) : EC (testLeaf q o x) c 0 := by
  have hs : permit ≤ c := by unfold permit;omega
  exact ((selectRun d o x).mono hs le_rfl).cond
    (fun _ => ((indexRun d x).mono hs le_rfl).keep
      (Guard.call (P:=fun q : Pool d m => (∀ k h, EC (q k h) c a) → EC (dispatch q) c 8)
        (fun q u => guardedDispatch q u hc) q e))
    (fun _ => (emptyEC m).mono hs le_rfl) (by omega)

@[macro_inline] def loopEC {p : Fin k → Code A (Prediction m)}
    (e : ∀ i, EC (p i) c 0) (hc : permit ≤ c) :
    EC (Answers.loop p (List.finRange k)) c 8 :=
  OnlineLocal.rangeLoop k
    (P:=fun l => EC (Answers.loop p l) c 8)
    (fun _ => by rw [Answers.loop];exact (emptyEC m).mono hc le_rfl)
    (fun i _ ih => by
      rw [Answers.loop]
      exact ((e i).keep ((EC.snd.seq EC.fst).cond (fun _ => EC.snd)
        (fun _ => EC.fst.seq (ih ())) (by unfold permit at hc;omega))).up (by decide))

@[noinline,nospecialize] def guardedLeaves (q : Guard (Pool d m))
    (e : ∀ k h, EC (q.spec k h) c a) (o : Fin m) (hc : a+2097152 ≤ c) :
    EC (testLeaves q.spec o) c 8 :=
  loopEC (fun x => leafEC e o x hc) (by unfold permit;omega)

@[noinline,nospecialize] def scan4 (p : Guard (Viewed d m)) (e : EC p.spec c 272)
    (hd : 6 ≤ d) (hc : 2097152 ≤ c) :
    EC (Frag.seek (Rect.trial hd) (Rect.give hd) p.spec) c 272 :=
  EC.scan (fun i => (trialEC hd i).mono (by unfold permit;omega) le_rfl)
    (fun i => (giveEC hd i).mono (by unfold permit;omega) le_rfl)
    (fun _ => e) (by omega)

@[noinline,nospecialize] def fixedScan (p : Guard (Viewed d m))
    (e : EC p.spec c 272) (hd : 6 ≤ d) (hc : 2097152 ≤ c) :
    EC ((Prepared.prep d m).keep (Frag.seek (Rect.trial hd) (Rect.give hd) p.spec))
      c 320 :=
  (((prepEC d m).mono (by unfold permit;omega) le_rfl).keep
    (scan4 p e hd hc)).up (by decide)

@[noinline,nospecialize] def visit (q : Guard (Pool d m))
    (e : ∀ k h, EC (q.spec k h) c a) (o : Fin m) (hd : 6 ≤ d) (hc : a+2097152 ≤ c) :
    EC (fromAtoms q.spec o hd) c 320 := by
  have ht : sweepCap ≤ c := by unfold sweepCap;omega
  exact (fixedScan (Guard.wrap (.keep (partition d o) (testLeaves q.spec o)))
    ((((partitionRun d o).mono ht le_rfl).keep
      (guardedLeaves q e o hc)).up (by decide) |>.adjust (Guard.spec_wrap _).symm)
    hd (by omega)).adjust (by simp only [Guard.spec_wrap];rfl)

@[macro_inline] def visitPool {q : Pool d m}
    (e : ∀ k h, EC (q k h) c a) (o : Fin m) (hd : 6 ≤ d) (hc : a+2097152 ≤ c) :
    EC (fromAtoms q o hd) c 320 :=
  Guard.call (P:=fun q : Pool d m =>
    (∀ k h, EC (q k h) c a) → EC (fromAtoms q o hd) c 320)
    (fun q g => visit q g o hd hc) q e

@[macro_inline] def play {f : OnlineInner.Family} (e : Runs f c a) :
    Plays (OnlineInner.join f) (c+a+2097152) 336 := by
  intro d m
  have hs : permit ≤ c+a+2097152 := by unfold permit;omega
  unfold OnlineInner.join
  refine (EC.branchD (fun hm => EC.branchD (fun hd =>
    visitPool (q:=fun k _ => f d k) (a:=a)
      (fun k _ => (e d k).mono (by omega) le_rfl) ⟨0,hm⟩ hd (by omega))
    (fun _ => (emptyEC m).mono hs le_rfl))
    (fun _ => (emptyEC m).mono hs le_rfl)).up (by decide)

end Rank2.OnlineInner
