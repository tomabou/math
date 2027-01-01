import FastLDMI.Audit.MutableLease.Exact
import FastLDMI.Blocking.Pipe.Scalar.Mutable

/-! # The optional store and the fork borrow -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Steps Micro
noncomputable section
set_option maxHeartbeats 140000

open Blocking.Route Blocking.Route.Pipe.Memo.Conveyor
open Control
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] (w : Zone I X K)
local notation "Bk" => CacheBook I X K
local notation "Fd" => ForkData I X K
local notation "Si" => Sides I
local notation "Pick" => Bk × Reply I K


def send : List Steps.Event :=
  [.load,.load,.load,.store,.store,.store,.jump]

def receive : List Steps.Event := [.load,.store,.jump]

def storeWith (zero : Finset I) (v : Bk) (u : Option (X × (I → K))) : Evaluation (Bk) :=
  match u with
  | none => ⟨v,.tag :: receive⟩
  | some (e,x) =>
    let q := writeWith w zero v e x
    ⟨q.value,[.tag,.load,.load] ++ send ++ q.events ++ receive⟩

def store := storeWith w ∅

def loanWith (zero : Finset I) (v : Bk) (f : Fd) : Evaluation (Bk) :=
  match f.loan with
  | none => ⟨v,.load :: .tag :: receive⟩
  | some (e,_) =>
    let q := writeWith w zero v e f.value
    ⟨q.value,[.load,.load,.tag,.load,.load] ++ send ++ q.events ++ receive⟩

def loan := loanWith w ∅

def Matches {A : Type} (j : Evaluation A) (r : MM.Result A) :=
  j.Emits r.value r.cost

theorem store_exact (v : Bk) (u : Option (X × (I → K))) :
    Matches (store w v u) (storeFresh w v u) := by
  rcases u with _ | ⟨a,x⟩
  · exact ⟨rfl,rfl⟩
  refine ⟨(write_exact w v a x).1,?_⟩
  have l := (write_exact w v a x).2
  unfold write at l
  simp only [store,storeWith,List.length_append,storeFresh,l]
  rfl

theorem loan_exact (v : Bk) (f : Fd) :
    Matches (loan w v f) (borrow w v f) := by
  unfold loan loanWith borrow
  rcases f.loan with _ | ⟨a,x⟩
  · exact ⟨rfl,rfl⟩
  refine ⟨(write_exact w v a f.value).1,?_⟩
  have l := (write_exact w v a f.value).2
  unfold write at l
  simp only [List.length_append,l]
  rfl

theorem store_events (v : Bk) (a : X) (x : I → K) :
    (store w v (some (a,x))).events.length = 129 + 156*w.dex.len := by
  rw [(store_exact w _ _).2]
  change 10 + (newMemo w).time (v,a,x) + 3 = _
  rw [full_clock]
  omega

theorem loan_events (v : Bk) (f : Fd) (h : f.loan.isSome) :
    (loan w v f).events.length = 131 + 156*w.dex.len := by
  rw [(loan_exact w _ _).2]
  unfold borrow
  rcases e : f.loan with _ | ⟨a,x⟩
  · simp [e] at h
  change 12 + (newMemo w).time (v,a,f.value) + 3 = _
  rw [full_clock]
  omega

end
end FastLDMI.Audit.MutableLease
