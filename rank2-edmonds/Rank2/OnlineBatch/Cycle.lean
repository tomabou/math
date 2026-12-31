import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Next

/-! One physical trial loop. Both budget comparisons are generated at the
visited counter, and only the live continuation constructs its successor. -/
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

abbrev Runner (r : Trial.Loop d m s q n I J C U B) (c : ℕ) :=
  ∀ (i : Fin n) (j : ℕ) (v : Frame m I J C U) (x : Files m q J B),
    EF (r i j v.logical x.logical) c 6

@[macro_inline] def stop (t : Bool) :
    EF (Trial.stop (d:=d) (m:=m) (s:=s) (q:=q) (I:=I) (J:=J) (C:=C) (U:=U) (B:=B) t)
      c 6 :=
  EF.exec (EC.fst.seq (EC.fst.seq EC.snd)) t

@[macro_inline] def check {A : Wire} (a b : ℕ) (hc : 0<c := by decide) :
    EC (Trial.limit (W:=A) a b) c 0 :=
  EC.le (EC.number a hc) (EC.plus (EC.number b hc) (EC.number 1 hc) hc) hc

@[macro_inline] def proceed (e : ProgramEC P k) {r : Trial.Loop d m s q n I J C U B}
    (go : Runner r c) (i : Fin n) (j : ℕ)
    (u : Frame m I J C U × Files m q J B × Bool)
    (hc : k+overhead m I J C U B+1 ≤ c := by decide) :
    EF (Trial.proceed P r i j (flagged u)) c 6 := by
  rcases u with ⟨v,x,_|_⟩
  · dsimp only [Trial.proceed,flagged,Bool.false_eq_true,ite_false]
    have h := hc
    unfold overhead at h
    refine EF'.mono (c:=c) (a:=0) ?_ le_rfl (by decide)
    refine EF'.test (b:=6) (d:=6*fee U+8*fee I+110+6+1) (check _ _ (by omega))
      (fun _ => stop false) (fun _ => ?_) (by omega)
    by_cases hi : i.val + 1 < n
    · rw [dite_eq_left hi]
      let i' : Fin n := ⟨i.val+1,hi⟩
      exact (e.refresh (c:=c) v i' (by omega)).bind
        (f:=fun y => r i' j y x.logical) (out:=id) (fun y => go i' j y x)
    rw [dite_eq_right hi]
    exact (stop false).mono le_rfl (by omega)
  exact go i (j+1) v x

variable [Numbered B]

@[macro_inline] def runTrialRaw (e : ProgramEC P k) (L : Badge m C) (fuel : ℕ)
    (i : Fin n) (j : ℕ) (v : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B+1 ≤ c := by decide) :
    EF (Trial.loop P L.logical fuel i j v.logical x.logical) c 6 := by
  refine descend (P:=fun f => Runner (Trial.loop P L.logical f) c)
    (fun _ _ _ _ _ => stop false) (fun f go i j v x => ?_) fuel i j v x
  have h := hc
  unfold overhead at h
  rw [Trial.loop]
  refine EF'.mono (c:=c) (a:=0) ?_ le_rfl (by decide)
  let p : EC (Trial.limit (W:=Trial.Desk d m s q I J C U B) (P.steps+1) j) c 0 := by
    rw [← e.steps_eq]
    exact check _ _ (by omega)
  refine EF'.test (b:=6) (d:=5*fee C+8*fee U+fee J+5*fee B+1202+6+1)
    p (fun _ => stop true) (fun _ => ?_) (by omega)
  exact (e.transition L v x hc).bind (f:=Trial.proceed P (Trial.loop P L.logical f) i j)
    (out:=id) (fun t => e.proceed (r:=Trial.loop P L.logical f) (go ()) i j t hc)

set_option maxHeartbeats 210000 in
@[noinline, nospecialize] def runTrialExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (L : Badge m C) (fuel : ℕ)
    (i : Fin n) (j : ℕ) (v : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B+1 ≤ c)
    (height : K → ℕ) (data : Storage (Trial.Desk d m s q I J C U B) K) :=
  (runTrialRaw e L fuel i j v x hc).run height data

@[noinline, nospecialize] def runTrialJob (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (L : Badge m C) (fuel : ℕ)
    (i : Fin n) (j : ℕ) (v : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B+1 ≤ c) :
    EF (Trial.loop guarded.spec L.logical fuel i j v.logical x.logical) c 6 :=
  { run := fun height data => runTrialExec guarded e L fuel i j v x hc height data
    ok := (runTrialRaw e L fuel i j v x hc).ok
    same := (runTrialRaw e L fuel i j v x hc).same }

@[macro_inline] def runTrial (e : ProgramEC P k) (L : Badge m C) (fuel : ℕ)
    (i : Fin n) (j : ℕ) (v : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B+1 ≤ c := by decide) :
    EF (Trial.loop P L.logical fuel i j v.logical x.logical) c 6 :=
  Guard.call (P:=fun g : Trial.Program d m s q n I J C U B =>
      ProgramEC g k → EF (Trial.loop g L.logical fuel i j v.logical x.logical) c 6)
    (fun g e => runTrialJob g e L fuel i j v x hc)
    (P) e

end Rank2.Online.Batch.ProgramEC
