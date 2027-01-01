import FastLDMI.Audit.DigitSteps.Code

/-! # Inductive finite executions with verified subroutine receipts -/

namespace FastLDMI.Scaling.DigitSteps
set_option maxHeartbeats 155000

variable {A B C : Type} {m : Nat}


variable {X S : Type} {P : Routines X S m}

/-- Each nested call retains its actual input, output and a proof of
the corresponding run. There is no constructor for an unverified time. -/
inductive Block (P : Routines X S m) where
  | unit (op : Op)
  | first (x : Arg X m) (y : S) (n : Nat) (run : P.first x y n)
  | next (x : Arg X m × S) (y : S) (n : Nat) (run : P.next x y n)

def Block.cost : Block P → Nat
  | .unit _ => 1
  | .first _ _ n _ => n
  | .next _ _ n _ => n

abbrev Log (P : Routines X S m) := List (Block P)

def ticks (l : Log P) := (l.map Block.cost).sum

def embed (P : Routines X S m) (l : List Op) : Log P :=
  l.map Block.unit

theorem ticks_append (l s : Log P) : ticks (l ++ s) = ticks l + ticks s := by
  simp [ticks]

theorem ticks_embed (P : Routines X S m) (l : List Op) :
    ticks (embed P l) = l.length := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    change 1 + ticks (embed P l) = l.length + 1
    rw [ih,Nat.add_comm]

abbrev Action (P : Routines X S m) (A B : Type) := A → B → Log P → Prop

/-- Execute the test code and charge the jump on the computed bit. -/
def guardLog (P : Routines X S m) {f : A → Bool} (p : Code f) (x : A) : Log P :=
  let b := eval p x
  embed P b.log ++ [.unit (.loopTest b.value)]

theorem ticks_guard (P : Routines X S m) {f : A → Bool} (p : Code f) (x : A) :
    ticks (guardLog P p x) = p.time x + 1 := by
  unfold guardLog
  rw [ticks_append,ticks_embed]
  exact congrArg (· + 1) (eval_spec p x).2

/-- One test per iteration and another at exit. An infinite execution
cannot supply a finite derivation of this relation. -/
inductive During {f : A → Bool} (c : Code f) (body : Action P A A) :
    Action P A A where
  | stop (x : A) (e : (eval c x).value = false) :
      During c body x x (guardLog P c x)
  | step {x y z : A} {l s : Log P} (e : (eval c x).value = true)
      (a : body x y l) (b : During c body y z s) :
      During c body x z (guardLog P c x ++ l ++ s)

/-- The semantics uses only the syntax and two specified subcall
relations. The task indexing the script is absent from the rules. -/
def execute {A B : Type} {t : Task A B} (s : Script P t) : Action P A B :=
  match s with
  | .localOp p => fun x y l =>
      let z := eval p x
      y = z.value ∧ l = embed P z.log
  | .first => fun x y l => ∃ n, ∃ e : P.first x y n, l = [.first x y n e]
  | .next => fun x y l => ∃ n, ∃ e : P.next x y n, l = [.next x y n e]
  | .seq a b => fun x z l =>
      ∃ y r q, execute a x y r ∧ execute b y z q ∧ l = r ++ [.unit .pass] ++ q
  | .save a => fun x z l =>
      ∃ y r, execute a x y r ∧ z = (x,y) ∧ l = r ++ [.unit .writeLeft,.unit .writeRight]
  | .loop c b => During c (execute b)

/-- Exact projection on both observations of a script run. -/
def Models (t : Task A B) (p : Action P A B) : Prop :=
  ∀ x y n, t x y n ↔ ∃ l, p x y l ∧ ticks l = n

end FastLDMI.Scaling.DigitSteps
