import NR15.Tier.ToStatic
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Desk
open NR53 Front Classical NR15.Petal
variable {F : Type} [Field F] [DecidableEq F] {i j k n t m cap goal : ℕ}
  {z : Agenda F} {s : Series F} {cards : Fin n → Agenda F}
  {pairs : Fin n → Fin n × Fin n}
  {I : Type*} {T : I → ℝ}
set_option maxHeartbeats 800000
open Vault
variable {S : Table F}
set_option maxRecDepth 4000

abbrev Work (F : Type) := (Box F × ℕ) × Table F

def bookLib (w : Work F) := w.1.1.1.2
def rootAt (w : Work F) := w.1.2
def headAt (w : Work F) := w.1.1.1.1
def pins (w : Work F) := (headAt w).1.1.1.2.1
def prices (w : Work F) := (headAt w).1.1.2
def total (w : Work F) := w.2.1.1
def cardsAt (w : Work F) (k : ℕ) := (w.2.1.2 k).1
def leftAt (w : Work F) (k : ℕ) := (w.2.1.2 k).2.1
def rightAt (w : Work F) (k : ℕ) := (w.2.1.2 k).2.2
def times (w : Work F) := w.2.2.2
def atTime (w : Work F) := w.2.2.1
def office (w : Work F) (k m p : ℕ) : Fields F :=
  (((k,rootAt w),pins w k,leftAt w k),(stack (bookLib w) k,cardsAt w k),
    (atTime w,m,p),(times w).2,rounds (bookLib w))

def visit (w : Work F) (k : ℕ) :=
  submit (Vault.shelf (bookLib w))
    (office w k (Clock.count (times w) (atTime w))
      (Clock.count (times w) (tag (cardsAt w k)).1))

def renew (w : Work F) :=
  Vault.next (bookLib w) (times w).2 (visit w)

theorem fixed_submit :
    Fixed F (fun v : (Work F × ℕ) × ℕ × ℕ =>
      submit (Vault.shelf (bookLib v.1.1)) (office v.1.1 v.1.2 v.2.1 v.2.2)) := by
  let X := (Work F × ℕ) × ℕ × ℕ
  have l : Fixed F (fun v : X => (bookLib v.1.1,v.1.2)) := by wireStep
  have a : Fixed F (fun v : X => office v.1.1 v.1.2 v.2.1 v.2.2) := by wireStep
  have t : Fixed F (fun v : X => (cardsAt v.1.1 v.1.2,atTime v.1.1)) := by wireStep
  have d := (a.pair ((a.pair (l.seq fixed_header)).seq fixed_project)).seq fixed_phase
  exact ((a.pair (d.pair (t.seq fixed_now))).seq fixed_output).congr
    (fun _ => (submit_eq _ _).symm)

theorem pay_visit (v : I → Work F × ℕ) :
    Paid F v (fun i => visit (v i).1 (v i).2)
      (fun i => (logFactor (times (v i).1).1:ℝ)) := by
  let T := fun i => (logFactor (times (v i).1).1:ℝ)
  have l : Budget T := fun i => Nat.one_le_cast.mpr (logFactor_pos _)
  have a : Fixed F (fun p : Work F × ℕ => (times p.1,atTime p.1)) := by wireStep
  have b : Fixed F (fun p : Work F × ℕ => (times p.1,(tag (cardsAt p.1 p.2)).1)) := by wireStep
  have h := (a.paid v l).seq (Clock.pay_count _)
  have t := (b.paid v l).seq (Clock.pay_count _)
  exact (Paid.input.pair (h.pair t)).seq (fixed_submit.paid _ l)

end NR15.Chamber.Desk

