import GMP.Execution.Loop

/-!
# Relational execution of control flow

Each premise names the value and trace of the same subexecution.
Only the selected branch has a premise. A terminating iteration runs
its second guard and returns immediately, without an index increment.
-/

namespace GMP.Execution.Physical

variable {X Y W : Type}

abbrev Run (X : Type) := Log X → Prop

def only (z : Log X) : Run X := fun y => z = y

def join (r : Run X) (f : X → Run Y) : Run Y := fun z =>
  ∃ a, r a ∧ ∃ b, f a.1 b ∧ (b.1, a.2 ++ .assign :: b.2) = z

def choose (r : Run Bool) (t f : Run X) : Run X := fun z =>
  ∃ a, r a ∧ ∃ b, (if a.1 then t else f) b ∧ (b.1, a.2 ++ .guard :: b.2) = z

def post (r : Run X) (g : X → Y) : Run Y := fun z =>
  ∃ a, r a ∧ (g a.1, a.2) = z

def carry (r : X → Run Y) (w : W × X) : Run (W × Y) := fun z =>
  ∃ a, r w.2 a ∧ ((w.1, a.1), a.2) = z

def repeatFrom (f : ℕ × X → Run X) : ℕ → ℕ → X → Run X
  | 0, _, x => only (x, [.guard])
  | n+1, i, x => fun z =>
    ∃ a, f (i,x) a ∧ ∃ b, repeatFrom f n (i+1) a.1 b ∧
      (b.1, .guard :: (a.2 ++ .arithmetic :: b.2)) = z

def stopFrom (f : ℕ × X → Run (X × Bool)) : ℕ → ℕ → X → Run X
  | 0, _, x => only (x, [.guard])
  | n+1, i, x => fun z =>
    ∃ a, f (i,x) a ∧
      if a.1.2 then (a.1.1, .guard :: (a.2 ++ [.guard])) = z
      else ∃ b, stopFrom f n (i+1) a.1.1 b ∧
        (b.1, .guard :: (a.2 ++ .guard :: .arithmetic :: b.2)) = z

theorem join_only (x : Log X) (f : X → Log Y) :
    join (only x) (fun t => only (f t)) = only (Execution.join x f) := by
  funext z
  simp [join, only, Execution.join]

theorem choose_only (b : Log Bool) (t f : Log X) :
    choose (only b) (only t) (only f) =
      only (Execution.choose b (fun _ => t) (fun _ => f)) := by
  funext z
  cases t
  cases f
  cases h : b.1 <;> simp [choose, only, Execution.choose, h]

theorem post_only (x : Log X) (g : X → Y) :
    post (only x) g = only (Execution.post x g) := by
  funext z
  simp [post, only, Execution.post]

theorem carry_only (f : X → Log Y) (w : W × X) :
    carry (fun t => only (f t)) w = only (Execution.carry f w) := by
  funext z
  simp [carry, only, Execution.carry]

theorem repeatFrom_only (f : ℕ × X → Log X) (n i : ℕ) (x : X) :
    repeatFrom (fun t => only (f t)) n i x = only (Execution.repeatFrom f n i x) := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    funext z
    rw [repeatFrom, Execution.repeatFrom]
    simp [ih, only]

theorem stopFrom_only (f : ℕ × X → Log (X × Bool)) (n i : ℕ) (x : X) :
    stopFrom (fun t => only (f t)) n i x = only (Execution.stopFrom f n i x) := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    funext z
    rw [stopFrom, Execution.stopFrom]
    cases h : (f (i,x)).1.2 <;> simp [ih, only, h]

end GMP.Execution.Physical
