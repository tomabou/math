import GMP.Time.Search.MiniDepth

/-!
# First writes in a Grow row
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

namespace Touch

abbrev Control := Kit × ℕ × ℕ
abbrev Input := Control × ℕ
abbrev Reply := Drain.Reply ℕ ℕ

def available (e : Control) (r : Rel) (x : ℕ) (k : ℕ) :=
  Kit.Valid k e.1 ∧ Represents k e.2.1 r ∧ e.2.2 = x ∧ x < k

def seek (z : Input) : Run Choice :=
  Cost.bind (times (z.1.1,z.1.2.1,z.2)) fun m =>
  selectRank (z.1.1,m,z.1.2.2)

def pulse (z : Input) : Run Reply :=
  Cost.bind (seek z) fun h =>
  branch (ret h.1) (fun _ =>
    Cost.bind (erase (z.1.1,z.2,h.2.2,h.2.2)) fun q => ret ((q,h.2.2),false))
    (fun _ => ret ((z.2,0),true))

def run (z : Input) : Run (Input × Array ℕ) :=
  Cost.bind (pairBudget z.1.1) fun n => Drain.run pulse 0 (n,z)

theorem seek_expr : Expr Bit seek := by certify_cost [times_expr,selectRank_expr]
theorem pulse_expr : Expr Bit pulse := by certify_cost [seek_expr,erase_expr]
theorem run_checked : Checked Bit run := by
  certify_cost [pairBudget_expr,Drain.run_checked pulse 0 pulse_expr .index .index]
theorem seek_cost (z : Input) : (seek z).2 = 36 := rfl

theorem pulse_cost (z : Input) : (pulse z).2 ≤ 52 := by
  cases h : (seek z).1.1 <;> simp [pulse,Cost.bind,seek_cost,h,branch,erase_cost,ret]

def remove (A : Pred) (j : ℕ) : Pred := fun i => A i ∧ i ≠ j
def covered (k : ℕ) (R : Pred) (A : Pred) := ∀ j < k, R j → ¬ A j

inductive Visit (k : ℕ) (R : Pred) : Pred → ℕ → Pred → Prop
| hit {A : Pred} {j : ℕ} (h : j < k) (w : R j) (a : A j) : Visit k R A j (remove A j)

abbrev History (k : ℕ) (R : Pred) := Drain.Trace (Visit k R) (covered k R)

noncomputable def left (k : ℕ) (A : Pred) := remaining k (fun x y => ¬square A x y)
def Shows (k w : ℕ) (A : Pred) := Represents k w (square A)

theorem decrease {k j : ℕ} {A : Pred} (h : j < k) (a : A j) :
    left k (remove A j) < left k A := by
  apply remaining_lt _ h h
  · exact fun n => n ⟨rfl,a⟩
  · exact fun g => g.2.2 rfl
  exact fun _ _ n g => n ⟨g.1,g.2.1⟩

end Touch

end GMP.Search.Mini

