import NR15.Tenure.Latest
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tenure

open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {p d D i j k l s e a h R b u n : ℕ} {c : Mem ℕ}



open NR15.Run
variable {X : Type} {α β γ : X → ℕ} {ω : X → Mem ℕ}

theorem power (r : Fixed F α) (k : ℕ) : Fixed F (fun x => α x ^ k) := by
  induction k with
  | zero => simpa using Fixed.num (F:=F) (X:=X) 1
  | succ k ih => simpa only [pow_succ] using ih.times r

theorem fixed_latest (p : Fixed F α) (w : Fixed F ω) (d : ℕ) :
    Fixed F (fun x => latest (α x) (ω x) d) := by
  induction d with
  | zero => exact Fixed.num 0
  | succ d ih =>
    exact .by_test (NR15.Run.le (power p d) (w.get (.num d))) (.num (d+1)) ih

theorem fixed_revise (s : Fixed F β) (u : Fixed F γ) (w : Fixed F ω) (d : ℕ) :
    Fixed F (fun x => revise d (β x) (γ x) (ω x)) := by
  induction d with
  | zero =>
    refine (Fixed.num (F:=F) (X:=X) 0).empty.congr ?_
    intro x;funext i;simp [revise,tab]
  | succ d ih =>
    have g : Fixed F (fun x => if d < β x then 0 else ω x d + γ x) :=
      .by_test ((Fixed.num d).lt s) (.num 0) ((w.get (.num d)).inc u)
    exact (ih.put (.num d) g).congr (fun x => tab_succ 0
      (fun i => if i < β x then 0 else ω x i + γ x) d)


end NR15.Tenure
