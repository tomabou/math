import NR15.Gate.Direct

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool} {z : ℕ × Mem ℕ}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}

/-- Charging by the largest cell over the written slice also permits a
nonconstant default. The charge is only used in the specification. -/
def arrayRate (n : X → ℕ) (e : X × ℕ → ℕ) (x : X) :=
  (n x+1)*((range (n x+1)).sup (fun i => e (x,i))+1)

theorem array_quick {n : X → ℕ} {e : X × ℕ → ℕ} {f : X × ℕ → Y₀}
    (v : Fixed F n) (h : Quick F e f) :
    Quick F (arrayRate n e) (fun x => tab (f (x,0)) (n x) (fun j => f (x,j))) := by
  let d := fun x => (range (n x+1)).sup fun i => e (x,i)
  have w (x : X) (i) (g : i ≤ n x) : e (x,i) ≤ d x :=
    le_sup (f:=fun i => e (x,i)) (mem_range.mpr (Nat.lt_succ_of_le g))
  have r (x : X) : d x ≤ arrayRate n e x :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have a := Quick.fixed (F:=F) (arrayRate n e)
    (show Fixed F (fun x : X => (x,(0:ℕ))) from Fixed.var.pair (Fixed.num 0))
  refine Paid.tabulate (n:=n) (U:=fun x => (d x:ℝ)+1)
    (f:=fun x i => f (x,i)) (Quick.unit _) (Quick.unit d) 1 ?_
    (v.paid _ (Quick.unit _)) (a.after h fun x => (w x 0 (Nat.zero_le _)).trans (r x)) ?_
  · intro x
    rw [Nat.cast_one,one_mul]
    have c : n x*(d x+1) ≤ arrayRate n e x := Nat.mul_le_mul_right _ (Nat.le_succ _)
    exact (by exact_mod_cast c : (n x:ℝ)*(d x+1) ≤ arrayRate n e x).trans
      (le_add_of_nonneg_right zero_le_one)
  exact h.app (a:=fun i : Tick n => (i.1,i.2.val))
    (fun _ => le_add_of_nonneg_left (by positivity))
    (fun i => (Nat.cast_le.mpr (w _ _ i.2.isLt.le)).trans (le_add_of_nonneg_right zero_le_one))

theorem array_rate_le {n : X → ℕ} {e : X × ℕ → ℕ} {x : X}
    (h : ∀ i ≤ n x, e (x,i) ≤ k) : arrayRate n e x ≤ (n x+1)*(k+1) :=
  Nat.mul_le_mul_left _ (Nat.succ_le_succ (Finset.sup_le fun i hi => h _ (Nat.le_of_lt_succ (mem_range.mp hi))))

theorem tab_quick {n : X → ℕ} {z : X → Y₀} {f : X × ℕ → Y₀}
    (v : Fixed F n) (b : Fixed F z) (g : Fixed F f) :
    Quick F n (fun x => tab (z x) (n x) (fun i => f (x,i))) :=
  v.payTab b g _ (Quick.unit _) fun _ => le_add_of_nonneg_right zero_le_one


end NR15.Gate
