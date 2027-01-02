import NR15.Run.Stack
import NR15.Run.Guard
/-! An adaptive interval computation. The left interval runs with the old
grid. Its output and the old grid determine the right grid. The actual
code uses an explicit stack and does not read any mathematical witnesses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Cascade
open NR53 NR15.Run NR15.Run.Flow
variable {F X : Type} [Field F] [DecidableEq F]
    {o t n k l r : ℕ} {G G' : Grid F} {x y z : X} {a b c d : ℝ}

abbrev Call (F : Type) := ℕ × ℕ × Grid F
abbrev Frame (F : Type) := Bool × Call F
abbrev State (F X : Type) := X × Flow.Stack (Frame F)
abbrev Act (F X : Type) := Row (Call F × X) X
abbrev Update (F X : Type) := Row (Call F × X) (Grid F)

def blank (F : Type) [Zero F] : Frame F := (false,0,0,fun _ _ => 0)
def call (o t : ℕ) (G : Grid F) : Frame F := (false,o,t,G)
def hand (o t : ℕ) (G : Grid F) : Frame F := (true,o,t,G)
def stack (x : X) (s : List (Frame F)) : State F X := (x,Stack.repr (blank F) s)
def live (p : State F X) := !Stack.ready p.2
def top (p : State F X) : Frame F := Stack.front p.2
def pop (p : State F X) := Stack.pop (blank F) p.2
def ask (p : State F X) : Call F × X := ((top p).2,p.1)
def split (p : State F X) : State F X :=
  let v := (top p).2
  (p.1,Stack.put (call v.1 (v.2.1/2) v.2.2) (Stack.put (true,v) (pop p)))
def reply (p : State F X) (G : Grid F) : State F X :=
  let v := (top p).2
  (p.1,Stack.put (call (v.1+v.2.1/2) (v.2.1-v.2.1/2) G) (pop p))

variable {s : List (Frame F)} {i : Frame F} {p q : State F X}
    {f : Act F X} {g : Update F X}

@[simp] theorem top_stack : top (stack x (i::s)) = i :=
  Stack.get_put ..
@[simp] theorem pop_stack : pop (stack x (i::s)) = Stack.repr (blank F) s :=
  Stack.remove ..
@[simp] theorem live_stack : live (stack x (i::s)) = true := by
  unfold live
  rw [show (stack x (i::s)).2 = Stack.put i (Stack.repr (blank F) s) by rfl,Stack.ready_put]
  rfl

inductive Solve (f : Act F X) (g : Update F X) : Row (Call F × X) X
  | nil (o : ℕ) (G : Grid F) (x : X) {a : ℝ} (h : 1 ≤ a) : Solve f g ((o,0,G),x) x a
  | one {o : ℕ} {G : Grid F} {x y : X} {a b : ℝ} (h : f ((o,1,G),x) y a) (w : 1 ≤ a) (u : a ≤ b) : Solve f g ((o,1,G),x) y b
  | fork {t o : ℕ} {G : Grid F} {x y : X} {a : ℝ} {G' : Grid F} {b : ℝ} {z : X} {c d : ℝ} (h : 1 < t) (left : Solve f g ((o,t/2,G),x) y a)
      (bridge : g ((o,t,G),y) G' b) (w : 1 ≤ b)
      (right : Solve f g ((o+t/2,t-t/2,G'),y) z c)
      (u : 1+a+b+c ≤ d) : Solve f g ((o,t,G),x) z d

inductive Step (f : Act F X) (g : Update F X) : Row (State F X) (State F X)
  | nil (o : ℕ) (G : Grid F) (x : X) (s : List (Frame F)) : Step f g (stack x (call o 0 G :: s)) (stack x s) 1
  | one {o : ℕ} {G : Grid F} {x y : X} {a : ℝ} (s : List (Frame F)) (h : f ((o,1,G),x) y a) (w : 1 ≤ a) :
      Step f g (stack x (call o 1 G :: s)) (stack y s) a
  | fork {t : ℕ} (o : ℕ) (G : Grid F) (x : X) (s : List (Frame F)) (h : 1 < t) :
      Step f g (stack x (call o t G :: s)) (stack x (call o (t/2) G :: hand o t G :: s)) 1
  | bridge {o t : ℕ} {G G' : Grid F} {x : X} {a : ℝ} (s : List (Frame F)) (h : g ((o,t,G),x) G' a) (w : 1 ≤ a) :
      Step f g (stack x (hand o t G :: s)) (stack x (call (o+t/2) (t-t/2) G' :: s)) a

theorem Step.on (h : Step f g p q a) : live p = true ∧ 1 ≤ a := by
  cases h <;> exact ⟨live_stack,by first | assumption | exact le_rfl⟩

end NR15.Flag.Aux.Cascade
