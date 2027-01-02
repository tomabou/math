import NR15.Horizon.Costed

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
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict}
variable {a₁ : Meter} {m₁ : Mem Bool} {s₀ : ℕ} {t' : Tape}
variable {g₀ : Horizon.Frame u b c D D' t a₁} {z : Alight.Result} {z₁ : ℝ}

namespace Horizon
variable {g : Prepared u b c D D' t a₁ d sens x₀ δ k τ}
  {r₁ : j ≤ tests t + 1} {w₁ : Archive b D a}
  {p₀ : Complete (part b c a₁ j) D' z}
variable {q : Report F} {r : ℝ} {o₁ : Report F}
variable {n₁ : ℕ} {v₁ : 0 < δ}
  {z₁' : State F X} {spent₀ : ℝ}
theorem Prepared.iterate (g : Prepared u b c D D' t a₁ d sens x₀ δ k τ) (h : ℕ)
    (slack : 0 < δ) (w₁ : Archive b D a) (q : Report F) (l : Fine u b c D' t a₁ n₁)
    (p₁ : space u ≤ 2^h*n₁) : Costed u b c D D' t a₁ d sens x₀ k slack a q n₁ h τ := by
  induction h using Nat.strong_induction_on generalizing a q n₁ with
  | h h ih =>
    let j := stamp (desk u b c D' t a₁ d x₀) a n₁
    have r₁ : j ≤ tests t+1 := pick_le (key (desk u b c D' t a₁ d x₀) a n₁)
    obtain ⟨z,p₀,T,P,i,r,v,y⟩ := g.once r₁ w₁ slack
    by_cases stop : i = 0 → j = tests t+1
    · exact stopCost v (n₁:=n₁) rfl y q l h stop
    push Not at stop
    obtain ⟨rfl,u₁⟩ := stop
    have lt := lt_of_le_of_ne r₁ u₁
    obtain ⟨s,g₁⟩ := v.continues (n₁:=n₁) rfl lt
    have pos : h ≠ 0 := by intro e;subst h;simp at p₁;omega
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
    apply stepCost v (n₁:=n₁) rfl y q l lt
    have e : credit u a₁ j ≤ n₁ := scored (key (desk u b c D' t a₁ d x₀) a n₁)
    apply ih h (Nat.lt_succ_self _) (v.paid_fail e).1 _ g₁
    rw [pow_succ,mul_assoc] at p₁;exact p₁

theorem space_le (a₀ : tall u < 2^height u) : space u ≤ 2^(2*height u+3)*1 := by
  rw [mul_one,pow_add,mul_comm 2 (height u),pow_mul,sq,show (2:ℕ)^3 = 8 from rfl]
  unfold space
  rw [mul_assoc,mul_comm 8]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul a₀.le a₀.le)

theorem Prepared.apply (g : Prepared u b c D D' t a₁ d sens x₀ δ k τ)
    (slack : 0 < δ) (w₁ : Archive b D a) :
    ∃ P i m q r, Useful u b c D D' t a₁ P i q m ∧
      replay sens k slack (desk u b c D' t a₁ d x₀,a) q r ∧
      r + pledge u τ m ≤ capital u τ b D a + spent u D' P τ (aim u a₁ t i) (rounds u) + 1 := by
  have y : Fine u b c D' t a₁ 1 := fun _ _ _ _ _ _ => Nat.le_add_right 1 _
  obtain ⟨P,i,m,x,r,l,w,f,e,v,p₀⟩ :=
    g.iterate (2*height u+3) slack w₁ (dummy F) y (space_le g.accurate.height)
  have e₀ := (Nat.cast_nonneg (α:=ℝ) l).trans (w.sum fun u => u.2.1)
  exact ⟨P,i,m,x.2.2,r+1,v,⟨by linarith,x,⟨l,r,w,e,f,le_rfl⟩,rfl⟩,
    by unfold rounds;linarith only [p₀]⟩
end Horizon

end NR15.Gate
