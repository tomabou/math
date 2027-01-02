import NR15.Tier.StudyPrepared
import NR15.Tier.StudySkin
import NR15.Digit.Launch

/-! Explicit recovery of the one-colour source at the exposed
axes, and numerical calculation of the motion horizon. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Branched NR15.Digit
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {I : Type*} {σ : ℝ} {T : I → Stage F} {X : I → Digit.Frame F} {f : I → Mem F}
  {k : ℕ}

abbrev source (t : Stage F) (x : Digit.Frame F) (a : Mem F) :=
  (t.input,panel x,a)

theorem pay_signal (p : 3/2 ≤ σ) (m : 2 ≤ k)
    (h : ∀ i, Thin (T i) (X i)) (f : I → Mem F) :
    Paid F (fun i => source (T i) (X i) (f i))
      (fun i => signal (T i) (X i) (f i)) (fun i => (T i).bill σ k) := by
  let A := fun i => fee σ (T i)
  let y := fun i => params (T i) (X i) (f i)
  have b : Budget A := fun i => room p (T i)
  have v : ∀ i, (↑(2*(T i).pairs:ℕ):ℝ) ≤ A i :=
    fun i => le_trans (by unfold span;norm_cast;omega) (covers p _)
  have e : ∀ i, Available (request (y i)) := by
    intro i
    obtain ⟨q⟩ := (h i).cert.witness
    exact (q.recovery_spec (f i)).1
  have z := (paid_recovery (fun i => request (y i)) e).snd.mono
    (U:=A) (fun i => (h i).invoice_bound p _ _)
  exact ((paid_params b).seq ((paid_request y b v).seq z)).grow _ (fun i => allowance p _ m)

theorem pay_amount (p : 3/2 ≤ σ) (m : 2 ≤ k)
    (h : ∀ i, Thin (T i) (X i)) :
    Paid F (fun i => issueAt (T i) (X i))
      (fun i => budgetAt (T i) (X i)) (fun i => (T i).bill σ k) := by
  let A := fun i => fee σ (T i)
  let a := fun i => ((T i).array,panel (X i))
  have b : Budget A := fun i => room p (T i)
  have q := fun i => allowance p (T i) m
  have v : ∀ i, ((T i).array.pairs:ℝ) ≤ A i :=
    fun i => le_trans (by change ((T i).pairs:ℝ) ≤ _; unfold span;norm_cast;omega) (covers p _)
  have l : ∀ i, (Digit.width (X i):ℝ) ≤ A i :=
    fun i => le_trans (by
      have z : Digit.width (X i) ≤ 2*((T i).pairs+(T i).rows) := (h i).cert.openFrame.span
      unfold span;norm_cast;omega) (covers p _)
  let Y := Input F × Bare F
  have y : Paid F a (fun i => Digit.weights (X i) (T i).array) A :=
    Fixed.payTab (show Fixed F (fun y : Y => y.1.pairs) by circuit) (.int 0)
      (show Fixed F (fun v : Y × ℕ => v.1.1.2.2 v.2 - if v.1.2.2.1 v.2 then (4:ℤ) else 0)
        by circuit) a b v
  have g := Paid.input (F:=F) (a:=a) (T:=A)
  have r := g.snd.fst.snd.snd.fst.fst.fst
  have j := (r.fst.fst.fst.pair r.snd).seq (paid_total _ b l)
  have w := (g.fst.fst.snd.pair y).seq (paid_total _ b v)
  have t := (j.pair w).thenFixed (show Fixed F (fun z : ℕ × ℕ => 1 + z.1 + 2*z.2) by circuit) b
  have c := Paid.input (F:=F) (a:=fun i => issueAt (T i) (X i)) (T:=fun i => (T i).bill σ k)
  have e := c.fst.seq (((Stage.pay_task (F:=F) (σ:=σ) (by linarith) k).pull T).fst)
  exact (e.pair c.snd).seq (t.grow _ q)

end NR15.Tier.Study
