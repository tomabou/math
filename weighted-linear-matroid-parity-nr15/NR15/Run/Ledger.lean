import NR15.Run.Wheel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S : Type} {B i j a m : ℕ}
  {xs ys zs ws : List X} {buf arr : Mem X}
  {s u v : S} {z : X}


open Pipe
variable {p : Motion S X} {r : Work S X} {K A ρ : ℝ}
  {l L w : List (Mem X)} {seat : Seat S X} {δ : ℝ}

/-- Costs for every output prefix allow the next stage to stop at
its exact input demand. Credit is the number of unused slots
times the surcharge per local tick. -/
def Ledger (r : Work S X) (K A : ℝ) (n : ℕ) (seat : Seat S X) (δ : ℝ)
    (l w : List (Mem X)) := ∀ j ≤ w.length, ∃ k ≤ l.length, ∃ t,
  Service check (move r) K A n seat (l.take k) (w.take j) t ∧
  t + k*A + δ ≤ j*(K+A) + A

variable {seat' : Seat S X} {out : Mem X} {δ' : ℝ}

theorem Ledger.empty (d : δ ≤ A) : Ledger r K A n seat δ l [] := by
  intro j e
  have : j = 0 := by simpa using e
  subst j
  exact ⟨0,Nat.zero_le _,0,.nil _,by simpa using d⟩

theorem Ledger.hold (h : Ledger r K A n seat' δ' l w)
    (e : 1 ≤ t) (z : want (seat,n) = false) (d : δ ≤ A)
    (p : ∀ y, move r ((seat,n),y) (seat',out) t)
    (c : t + δ ≤ K+A + δ') :
    Ledger r K A n seat δ l (out::w) := by
  rintro (_|j) le
  · exact ⟨0,Nat.zero_le _,0,.nil _,by simpa using d⟩
  obtain ⟨k,o,y,v,b⟩ := h j (Nat.succ_le_succ_iff.mp le)
  refine ⟨k,o,t+y,.hold e ⟨z.symm,e⟩ p v,?_⟩
  push_cast
  linarith only [c,b]

theorem Ledger.take (h : Ledger r K A n seat' δ' l w)
    (e : 1 ≤ t) (z : want (seat,n) = true) (d : δ ≤ A)
    (p : move r ((seat,n),arr) (seat',out) t)
    (c : t + A + δ ≤ K+A + δ') :
    Ledger r K A n seat δ (arr::l) (out::w) := by
  rintro (_|j) le
  · exact ⟨0,Nat.zero_le _,0,.nil _,by simpa using d⟩
  obtain ⟨k,o,y,v,b⟩ := h j (Nat.succ_le_succ_iff.mp le)
  refine ⟨k+1,Nat.succ_le_succ o,t+y,.take e ⟨z.symm,e⟩ p v,?_⟩
  push_cast
  linarith only [c,b]

def Ready (r : Work S X) (K A : ℝ) (d : Mem (Seat S X)) (n : ℕ) (l : List (Mem X)) :=
  ∀ j ≤ l.length, Plan check (move r) K A d n (l.take j)

variable {d : Mem (Seat S X)}

theorem Ready.pass (h : Ready r K A d n l) (z : Ledger r K A n (d n) 0 l w) :
    Ready r K A d (n+1) w := by
  intro j e
  obtain ⟨k,o,y,v,b⟩ := z j e
  apply Plan.step (h k o) v
  simpa [List.length_take,min_eq_left o,min_eq_left e] using b

theorem ready_empty (K A : ℝ) (d : Mem (Seat S X)) (r : Work S X) :
    Ready r K A d 0 [] := by
  intro j e
  rw [List.take_nil]
  exact .zero

end Flow

end NR15.Run
