import FastLDMI.Audit.MutableLease.Tokens

/-! # Reusing a single shared all-false mask in every actual assignment

An arbitrary unused cell in a table need not be destroyed. Writing at
the given key keeps all four old references at each different key. -/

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


def Ticket.present (clear : Finset I) : Ticket I X K → Evaluation (Bk)
  | .flat b u => storeWith w clear b u
  | .fork b f => loanWith w clear b f
  | .fresh v a x => writeWith w clear v a x
  | .test v a x => admission w clear v a x

omit [Fintype I] in
theorem Ticket.zero (p : Ticket I X K) : p.present w ∅ = p.issue w := by
  cases p <;> rfl

theorem references (clear : Finset I) (e : clear = ∅)
    (v : Bk) (a : X) (x : I → K) :
    let m := (writeWith w clear v a x).value
    (a ∈ m.1.used ∧ m.1.val a = x ∧ m.1.key a = a ∧ m.1.mask a = clear ∧ m.2 a = none) ∧
    ∀ b, b ≠ a →
      (b ∈ m.1.used ↔ b ∈ v.1.used) ∧ m.1.val b = v.1.val b ∧ m.1.key b = v.1.key b ∧
        m.1.mask b = v.1.mask b ∧ m.2 b = v.2 b := by
  subst clear
  dsimp only
  have h := (write_exact w v a x).1
  unfold write at h
  rw [h]
  simp only [Program.value]
  constructor
  · simp [CacheBook.insert,Memo.add,warm]
  intro b g
  simp [CacheBook.insert,Memo.add,warm,g]

def spentWith (clear : Finset I) (l : List (Ticket I X K)) :=
  (l.map fun p => (p.present w clear).events.length).sum

omit [Fintype I] in
theorem spentWith_zero (l : List (Ticket I X K)) : spentWith w ∅ l = spent w l := by
  simp only [spentWith,spent,Ticket.zero]

variable {A : Type}

structure FromHandle (clear : Finset I) (v : Report I X K A) (out : MM.Result A) : Prop where
  result : v.value = out.value
  exactTime : v.rest + spentWith w clear v.edits = out.cost
  issued : ∀ p ∈ v.edits, p.present w clear = p.issue w ∧ Matches (p.present w clear) (p.exec w)

theorem handle (clear : Finset I) (e : clear = ∅) (v : Report I X K A) (out : MM.Result A)
    (h : Invoice w v out) : FromHandle w clear v out := by
  subst clear
  refine ⟨h.1,?_,fun p _ => ⟨p.zero w,?_⟩⟩
  · rw [spentWith_zero]
    exact h.2
  rw [Ticket.zero]
  exact p.exact w

end
end FastLDMI.Audit.MutableLease
