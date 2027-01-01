import FastLDMI.Audit.Eliminate
import FastLDMI.MM.Tasks

/-!
Application of the stack interpreter to the elimination interface.
The stack construction is executed once at entry. No proof about the
rank profile is consulted while running the program.
-/
namespace FastLDMI.Audit.Stack
open MM MM.Schur

variable {F A B : Type} [Field F] [DecidableEq F] {m n h : ℕ}

theorem frame_width (d : Frame h) : d.rows.length = width h := by
  rw [d.rows.correct,width_eq]

def inverse (s : Seed) (m n h : ℕ) : Proc (Frame h × Rect F m n) (Rect F n m) :=
  let x : Expr F (Frame h × Rect F m n) (Env F h) :=
    Expr.fst.pair (Expr.snd.pipe (Expr.resize (width h) (width h)))
  bind (bind (x.run s) (solve s)) ((Expr.resize n m).run s)

theorem inverse_exact (s : Seed) :
    inverse (F:=F) s m n h = (solution m n h).run s := by
  rw [inverse,show (solve (F:=F) (h:=h) s) = (recursive h).run s from funext (solve_exact s)]
  simp only [bind_run]
  rfl

def describe (s : Seed) (hm : m ≤ width h) (hn : n ≤ width h) :
    Proc (Frame h × Rect F m n) (Report F m n) :=
  bind (both (Expr.snd.run (F:=F) s) (inverse s m n h)) ((Schur.describe hm hn).run s)

theorem describe_exact (s : Seed) (hm : m ≤ width h) (hn : n ≤ width h) :
    describe (F:=F) s hm hn = (report h hm hn).run s := by
  simp only [describe,inverse_exact,both_run,bind_run]
  rfl

def run (s : Seed) (x : Rect F m n) : Result (Report F m n) :=
  let d := dimensions m n
  let y := describe s (fits m n).1 (fits m n).2.1 (d.value.stack,x)
  ⟨y.value,2+2+1+d.cost+1+2+2+1+y.cost⟩

theorem run_exact (s : Seed) (x : Rect F m n) : run s x = eliminate s x := by
  simp only [run,describe_exact]
  rfl

theorem task (s : Seed) (x : Rect F m n) (z : Report F m n) (t : ℕ) :
    eliminateTask s x z t ↔ run s x = ⟨z,t⟩ := by
  rw [run_exact]; rfl

end FastLDMI.Audit.Stack
