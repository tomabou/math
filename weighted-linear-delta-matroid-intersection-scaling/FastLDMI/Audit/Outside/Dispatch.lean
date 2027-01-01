import FastLDMI.Audit.Outside.Port

/-!
# Sharing the returned table, inbox and control state in the online run

There is one test of the child's answer and the hard-stop flag.
The optional second subcall is charged exactly on the resume branch.
The CPU piece uses the same amortized burst fee as `run`.
Neither the ledger view nor the proof that the backend is interchangeable
is evaluated as a separate run.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I K D P Q : Type}
open Flow
variable {R J : Type}

abbrev Packet (p : Port I K D) (T : Type) :=
  Result (ArrivalLog I D T × p.Table × Station.Inbox I K)

def account (p : Port I K D) (T : Type) (x : Result (ArrivalLog I D T) × p.Reply) :
    Packet p T :=
  ⟨(x.1.value,(reply p x.2).value),x.1.cost+(reply p x.2).cost⟩

def stop (p : Port I K D) (a : Result (Delivery I D P Q R)) (t : Result (p.Table × Station.Inbox I K))
    (b : Packet p J) : Packet p (R × J) :=
  ⟨(⟨(a.value.state,b.value.1.state),b.value.1.cache,b.value.1.answer,
      .send a.value.request b.value.1.ledger .done⟩,b.value.2),
    drain+a.cost+threadTime+t.cost+b.cost+finishHere+closeTime⟩

def more (p : Port I K D) (a : Result (Delivery I D P Q R)) (t : Result (p.Table × Station.Inbox I K))
    (b : Packet p J) (c : Packet p (R × J)) : Packet p (R × J) :=
  ⟨({c.value.1 with ledger := .send a.value.request b.value.1.ledger c.value.1.ledger},c.value.2),
    drain+a.cost+threadTime+t.cost+b.cost+resumeHere+c.cost⟩

theorem stop_ok (p : Port I K D) (a : Result (Delivery I D P Q R)) (t : p.Reply)
    (b : Result (ArrivalLog I D J) × p.Reply) :
    stop p a (reply p t) (account p J b) =
    account p (R × J) (absorb a b.1,p.thread t b.2 (p.wind b.2.1.value b.2.2.value)) := by
  simp only [account,thread_exact,wind_exact,stop,absorb]
  congr 1
  omega

theorem more_ok (p : Port I K D) (a : Result (Delivery I D P Q R)) (t : p.Reply)
    (b : Result (ArrivalLog I D J) × p.Reply)
    (c : Result (ArrivalLog I D (R × J)) × p.Reply) :
    more p a (reply p t) (account p J b) (account p (R × J) c) =
    account p (R × J) (rerun a b.1 c.1,p.thread t b.2 c.2) := by
  simp only [account,thread_exact,more,rerun]
  congr 1
  omega

variable [LinearOrder I] [Field K] {α : Cable I P}

def dispatch (p : Port I K D) (l cap : ℕ) : ℕ → {P : Type} → {α : Cable I P} →
    (g : Rig I K D α) → g.State → List α.Wire → Finset I → p.Table → Station.Inbox I K →
    Packet p g.State
  | _,_,_,.finish,s,xs,C,y,m =>
    ⟨(⟨s,C,!xs.isEmpty,.done⟩,y,m),destination+closeTime⟩
  | 0,_,_,.layer _ _ _,s,_,C,y,m =>
    ⟨(⟨s,C,false,.done⟩,y,m),spent+closeTime⟩
  | n+1,_,_,.layer u k r,s,xs,C,y,m =>
    let a := runBurst l u k m cap C s.1 xs
    let t := reply p (p.serve a.value.request y m)
    let b := dispatch p l cap n r s.2 a.value.sent a.value.cache t.value.1 t.value.2
    if b.value.1.answer || !a.value.hard then stop p a t b
    else
      let c := dispatch p l cap n (.layer u k r)
        (a.value.state,b.value.1.state) a.value.rest b.value.1.cache b.value.2.1 b.value.2.2
      more p a t b c
termination_by structural fuel _ _ _ _ _ _ _ _ => fuel

theorem dispatch_exact (p : Port I K D) (l cap n : ℕ)
    (g : Rig I K D α) (s : g.State) (xs : List α.Wire)
    (C : Finset I) (y : p.Table) (m : Station.Inbox I K) :
    dispatch p l cap n g s xs C y m = account p g.State (run p l cap n g s xs C y m) := by
  induction n generalizing P α C y m with
  | zero => cases g <;> rfl
  | succ n ih =>
    cases g with
    | finish => rfl
    | layer u k r =>
      rw [dispatch,run]
      simp only [ih]
      split
      next h =>
        simp only [account,reply] at h
        rw [if_pos h]
        exact stop_ok _ _ _ _
      next h =>
        simp only [account,reply] at h
        rw [if_neg h]
        exact more_ok _ _ _ _ _

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
