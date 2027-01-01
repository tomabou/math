import FastLDMI.Audit.LiveMM.Solve
import FastLDMI.Audit.Matrices

/-! Rectangular generalized inverse and rank profile, each with one stack construction. -/

namespace FastLDMI.Audit.LiveMM
open MM MM.Schur FieldCheck
open FastLDMI.Audit.Stack (Proc bind both tested Level old)

variable {F A B C : Type} [Field F] [DecidableEq F] {z : F → Bool} {m n k h : ℕ}

def inverse (z : F → Bool) (s : Seed) (m n h : ℕ) :
    Proc (Frame h × Rect F m n) (Rect F n m) :=
  let x : Expr F (Frame h × Rect F m n) (Env F h) :=
    Expr.fst.pair (Expr.snd.pipe (Expr.resize (width h) (width h)))
  bind (bind (call z s x) (solve z s)) (call z s (Expr.resize n m))

theorem inverse_eq (hz : ∀ a, z a = true ↔ a = 0) (s : Seed) :
    inverse z s m n h = Audit.Stack.inverse s m n h := by
  let D := fun i => i = m ∨ i = n ∨ i = width h
  have l : D m := Or.inl rfl
  have r : D n := Or.inr (Or.inl rfl)
  have d : D (width h) := Or.inr (Or.inr rfl)
  let input : Expr F (Frame h × Rect F m n) (Env F h) :=
    Expr.fst.pair (Expr.snd.pipe (Expr.resize (width h) (width h)))
  have x : ready D input :=
    ready.fst.pair (ready.snd.pipe (ready.resize l r d d))
  dsimp only [input] at x
  rw [inverse,call_eq hz s x,call_eq hz s (ready.resize d d r l),
    show (solve (h := h) z s) = Audit.Stack.solve s from funext (solve_eq hz s)]
  rfl

def describe (z : F → Bool) (s : Seed) (hm : m ≤ width h) (hn : n ≤ width h) :
    Proc (Frame h × Rect F m n) (Report F m n) :=
  bind (both (call z s Expr.snd) (inverse z s m n h)) (call z s (Schur.describe hm hn))

theorem describe_eq (hz : ∀ a, z a = true ↔ a = 0) (s : Seed)
    (hm : m ≤ width h) (hn : n ≤ width h) :
    describe z s hm hn = Audit.Stack.describe s hm hn := by
  let D := fun i => i = m ∨ i = n ∨ i = width h
  have l : D m := Or.inl rfl
  have r : D n := Or.inr (Or.inl rfl)
  have d : D (width h) := Or.inr (Or.inr rfl)
  rw [describe,inverse_eq hz,call_eq hz s (ready.describe l r d hm hn)]
  rfl

def generalized (z : F → Bool) (s : Seed) (x : Rect F m n) : Result (Rect F n m) :=
  let d := dimensions m n
  let y := inverse z s m n d.value.height (d.value.stack,x)
  ⟨y.value,2+2+1+d.cost+1+2+2+1+y.cost⟩

theorem generalized_exact (hz : ∀ a, z a = true ↔ a = 0) (s : Seed) (x : Rect F m n) :
    generalized z s x = Schur.generalized s x := by
  simp only [generalized,inverse_eq hz,Audit.Stack.inverse_exact]
  rfl

def eliminate (z : F → Bool) (s : Seed) (x : Rect F m n) : Result (Report F m n) :=
  let d := dimensions m n
  let y := describe z s (fits m n).1 (fits m n).2.1 (d.value.stack,x)
  ⟨y.value,2+2+1+d.cost+1+2+2+1+y.cost⟩

theorem eliminate_exact (hz : ∀ a, z a = true ↔ a = 0) (s : Seed) (x : Rect F m n) :
    eliminate z s x = Schur.eliminate s x := by
  rw [← Audit.Stack.run_exact]
  simp only [eliminate,describe_eq hz,Audit.Stack.run]

end FastLDMI.Audit.LiveMM
