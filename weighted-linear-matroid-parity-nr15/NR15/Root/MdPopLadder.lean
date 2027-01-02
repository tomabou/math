import NR15.Root.MdPopPass
import NR15.Flag.LookPay
import NR15.Flag.StackFlow
import NR53.DelayLoop
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo.Pop
open NR53 NR53.Branched NR53.Phys
open NR15.Stairs NR15.Root.Solo.Relaunch NR15.Run
open NR15.Flag.Lookahead NR15.Flag.Tail
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {δ : ℝ}
    {C : ℕ} {solver : NR53.Recovery.Book.Solver F}
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

/-- Packed opening parameters, followed by the current and observed pair masks,
the first stopping level, the growth factor, and the threshold. -/
abbrev March (F : Type) := Pitch.Key × ℕ × ℕ × ℕ × Bunch F × Mem Bool × Mem Bool × ℕ × ℕ × ℕ

def beginAt (h : Pitch) (n p r : ℕ) (y : Bunch F) (x z : Mem Bool) (j f T : ℕ) : March F :=
  (h.key,n,p,r,y,x,z,j,f,T)

abbrev Spot (F : Type) := Bunch F × Mem Bool

namespace March
variable (s : March F)
abbrev scale := Pitch.ofKey s.1
abbrev n := s.2.1
abbrev p := s.2.2.1
abbrev r := s.2.2.2.1
abbrev initial := s.2.2.2.2.1
abbrev book := s.2.2.2.2.2
abbrev start := s.book.1
abbrev observed := s.book.2.1
abbrev first := s.book.2.2.1
abbrev factor := s.book.2.2.2.1
abbrev threshold := s.book.2.2.2.2

def input (i : ℕ) (a : Spot F) : Address F :=
  (s.1,i,s.n,s.p,s.r,a.1,s.start,a.2)

variable (solve : NR53.Recovery.Book.Solver F)
def trail : ℕ → Spot F
  | 0 => (s.initial,s.start)
  | k+1 =>
    let x := load (s.input k (trail k))
    (output x solve,x.1.next solve)

def order (i : ℕ) := (load (s.input i (s.trail solve i))).1
def due (i : ℕ) := (s.trail solve i).1.2.2 i

def mark (i : ℕ) := (s.trail solve i).2
def selection (i : ℕ) := oldMark s.p (s.mark solve i)
def total (i : ℕ) := distance (s.selection solve 0) (s.selection solve i)
def score (i : ℕ) :=
  NR15.Flag.Lookahead.count (s.selection solve 0) (s.selection solve i) (oldMark s.p s.observed)

theorem order_dim (i : ℕ) : (s.order solve i).dim = s.n := rfl
theorem order_total (i : ℕ) : (s.order solve i).total = s.scale.N := rfl
theorem mark_zero : s.mark solve 0 = s.start := rfl
theorem old : s.selection solve 0 = oldMark s.p s.start := rfl
theorem next_mark (i : ℕ) : s.mark solve (i+1) = (s.order solve i).next solve := rfl

theorem age (i : ℕ) : (s.trail solve (i+1)).1.2.2 =
    NR15.Payments.Stack.pop (s.trail solve i).1.2.2 i := rfl

def bill : ℕ → ℕ
  | 0 => 0
  | i+1 => bill i + s.due solve i

theorem flow (i : ℕ) (h : i ≤ s.scale.d+1) :
    NR15.Payments.Stack.Flow s.scale.d s.initial.2.2 (s.trail solve i).1.2.2 i (s.bill solve i) := by
  induction i with
  | zero => exact .same _ _
  | succ i ih =>
    rw [s.age,bill]
    exact (ih (by omega)).seq (.popped _ (by omega))

end March
end NR15.Root.Cargo.Pop
