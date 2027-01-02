import NR15.Tier.SySignal
import NR15.Tier.SyCircuit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}
variable [DecidableEq F] {f : Forecast F} {o w : State F}
variable {J : Type*} {T : J → ℝ}
  (q₀ : Budget T) {B : J → ArrayIn F} (q₁ : ∀ i, ((B i).1:ℝ) ≤ T i)
  (x₀ : J → State F) (y₀ : J → Mode F) (cap : J → ℕ)


theorem fixed_step : Fixed F (fun z : Ticket F => take z) := by
  unfold take step rolledBack opens expires
  wireStep

theorem fixed_limit : Fixed F (fun z : ((ℕ × ℕ × ℕ) × Arc F × Arc F) =>
    tick z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2) := by
  wireStep

include q₀ in
theorem pay_best {X : Type} (a : J → X) {span : X → ℕ} {f : X → ℕ → F}
    (e : Fixed F span) (p : Fixed F (fun z : X × ℕ => f z.1 z.2))
    (v : ∀ i, (span (a i) : ℝ) ≤ T i) :
    Paid F a (fun i => best (span (a i)) (f (a i))) T :=
  e.argmax (g:=fun z => decide (f z.1 z.2 ≠ 0)) (NR15.Run.neg (p:=fun z : X × ℕ => f z.1 z.2 = 0) (NR15.Run.fieldEq p (.lit 0))) (.int 0) a q₀ v

include q₀ in
theorem pay_check {X : Type} (a : J → X) {span : X → ℕ} {f : X → ℕ → F}
    (e : Fixed F span) (p : Fixed F (fun z : X × ℕ => f z.1 z.2))
    (v : ∀ i, (span (a i) : ℝ) ≤ T i) :
    Paid F a (fun i => check (span (a i)) (f (a i))) T := by
  have r := pay_best q₀ a e p v
  have y : Fixed F (fun z : X × ℕ => decide (z.2 < span z.1 ∧ f z.1 z.2 ≠ 0)) := by
    apply NR15.Run.TierCompiler.conjunction
    · exact Fixed.var.snd.lt (Fixed.var.fst.seq e)
    exact NR15.Run.neg (p:=fun z : X × ℕ => f z.1 z.2 = 0) (NR15.Run.fieldEq p (.lit 0))
  exact (Paid.input.pair r).seq (y.paid _ q₀)

end NR15.Solo
