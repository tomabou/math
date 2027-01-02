import NR15.Flag.LanePaid

/-! LF9 charged on real stage logs. Each task may use a different
set of stages, rows, and columns. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lane
open NR53 NR15.Run Roster Finset
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t a b L : ℕ}

open Assembly.Cache Assembly

abbrev Batch (F : Type) := ℕ × Mem (Tray F)

def blank (z : Batch F) : Assembly.Task F × Tray F :=
  (((((0,0),0,0),fun _ _ => (false,0,0),fun _ _ => 0),0,0),z.2 0)

def tasks (z : Batch F) : Requests F (Tray F) :=
  (z.1,tab (blank z) z.1 (request ∘ z.2))

def output (z : Batch F) := Cache.answer read (tasks z)

variable {δ : ℝ} {M r : ℕ} {S : Finset Cell} {A B : ℕ → ℕ} {p : Cell → ℕ}
    {z : Batch F} (s : Schedule (layout (tasks z)) n M r S A B p)

theorem at_task (u : i < z.1) : (tasks z).2 i = request (z.2 i) :=
  tab_in _ _ u

theorem at_job (u : i < z.1) : (layout (tasks z)).2 i = problem (z.2 i) :=
  congrArg Prod.fst (at_task u)

include s in
theorem spec (h : i < z.1) (u : j < Lane.rows (z.2 i)) (w : k < Lane.cols (z.2 i)) :
    output z i j k = ∑ l ∈ range (len (z.2 i)), increase (z.2 i) j k l := by
  have q := Cache.correct read s (i:=i) (j:=j) (k:=k) h
  rw [at_task h] at q
  refine (q u w).trans ?_
  refine sum_congr rfl ?_
  intro l v
  simp only [request,event_eq u (mem_range.mp v)]
  exact query _ _ _ _

end NR15.Flag.Lane
