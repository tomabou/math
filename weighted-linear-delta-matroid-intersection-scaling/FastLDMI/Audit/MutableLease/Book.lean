import FastLDMI.Audit.MutableLease.Admit
import FastLDMI.Blocking.Pipe.Scalar.FlatFrame
import FastLDMI.Blocking.Pipe.Scalar.DuelMachine

/-! # Each request remembers the actual input to an edit

The recursive caller passes only the updated value to each successor.
The list of previous requests is a mathematical observation. -/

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


inductive Ticket (I X K : Type)
  | flat (v : CacheBook I X K) (u : Option (X × (I → K)))
  | fork (v : CacheBook I X K) (f : ForkData I X K)
  | fresh (v : CacheBook I X K) (a : X) (x : I → K)
  | test (v : CacheBook I X K) (a : X) (x : I → K)

def Ticket.issue : Ticket I X K → Evaluation (Bk)
  | .flat b u => store w b u
  | .fork b f => loan w b f
  | .fresh v a x => write w v a x
  | .test v a x => admission w ∅ v a x

def Ticket.exec : Ticket I X K → MM.Result (Bk)
  | .flat b u => storeFresh w b u
  | .fork b f => borrow w b f
  | .fresh v a x => (newMemo w).run (v,a,x)
  | .test v a x => (addMemo w).run (v,a,x)

theorem Ticket.exact (p : Ticket I X K) :
    Matches (p.issue w) (p.exec w) := by
  cases p with
  | flat v u => exact store_exact w v u
  | fork v f => exact loan_exact w v f
  | fresh v a x => exact write_exact w v a x
  | test v a x => exact admission_exact w v a x

structure Report (I X K A : Type) where
  value : A
  rest : ℕ
  edits : List (Ticket I X K)

abbrev Bill (I X K : Type) := Report I X K (CacheBook I X K × Reply I K)

def spent (l : List (Ticket I X K)) :=
  (l.map fun p => (p.issue w).events.length).sum

theorem cons_spent (p : Ticket I X K) (l : List (Ticket I X K)) :
    spent w (p::l) = (p.exec w).cost + spent w l := by
  simp only [spent,List.map_cons,List.sum_cons,(p.exact w).2]

omit [Fintype I] in
theorem append_spent (l r : List (Ticket I X K)) :
    spent w (l ++ r) = spent w l + spent w r := by
  simp only [spent,List.map_append,List.sum_append]

def Invoice {A : Type} (p : Report I X K A) (z : MM.Result A) :=
  p.value = z.value ∧ p.rest + spent w p.edits = z.cost


omit [Fintype I] in
theorem no_edits {A : Type} (t : MM.Result A) :
    Invoice w ⟨t.value,t.cost,[]⟩ t := ⟨rfl,Nat.add_zero _⟩

end
end FastLDMI.Audit.MutableLease
