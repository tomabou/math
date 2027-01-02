import NR15.Tier.StudyExit
/-! Compile the physical issuer together with the explicit M1 and
label code into the signed terminal interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Record
open NR53 NR53.Front NR53.Phys NR53.Phase NR15.Digit Finset
open NR15.Flag.Ordered NR15.Tier.Study.Witness.Endpoint NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ} {s : Passes F σ}
  (u : Record s) (j : SignedTerminal.Job F)

variable {γ : OA.Service F} {C k d : ℕ}

theorem tested_bill (s : Passes F σ) (j : SignedTerminal.Job F) (d : ℕ) :
    (j.test s).bill σ d = j.t.per σ d :=
  congrArg₂ (rate σ d) (show (j.test s).x.rows = j.t.x.rows from rfl)
    (show (j.test s).x.pairs = j.t.x.pairs from rfl)

theorem tested_lag (s : Passes F σ) (j : SignedTerminal.Job F) :
    Digit.lag s.delay (j.test s).x.rows (j.test s).x.pairs = stop j s :=
  congrArg₂ (lag s.delay) (show (j.test s).x.rows = j.t.x.rows from rfl)
    (show (j.test s).x.pairs = j.t.x.pairs from rfl)

theorem solved (p : 1 ≤ σ) (g : Bill F γ) (c : 1 ≤ C)
    (l : ∀ n, OA.Engine γ n (overhead C k n))
    {out : SignedTerminal.Job F → Sheet F}
    (h : Paced F SignedTerminal.Job.input out (fun j => j.t.per σ d)
      (fun j => stop j s))
    (m : ∀ j, Issued (node s j) (u.rotated j) (u.query j) (out j)) :
    Nonempty (SignedTerminal.Solver s) := by
  let a := fun j : SignedTerminal.Job F => (j.t.x.pairs,out j)
  choose y r q using fun j => u.obtained j (m j) (overhead_one c k _) (l _)
  have z : Paid F a y
      (fun j => Witness.Endpoint.budget (node s j) (overhead C k (span (node s j)))) :=
    (pay_core g).paid r
  have t : Paid F a y (fun j => j.t.per σ (d+k)) := by
    apply z.grow (12*C*Digit.scale σ 360 k)
    intro i
    refine (ceiling (node s i) C k p).trans ?_
    rw [show (node s i).bill σ k = i.t.per σ k from eq_bill s (last i) k]
    exact mul_le_mul_of_nonneg_left (task_mono _ (Nat.le_add_left _ _)) (by positivity)
  have v : Paced F SignedTerminal.Job.input a (fun j => j.t.per σ (d+k))
      (fun j => stop j s) := by
    have x := (Paid.input (F:=F) (a:=SignedTerminal.Job.input (F:=F))
      (T:=fun j => j.t.per σ (d+k))).fst.fst.fst.snd
    exact (x.paced _).pair (h.mono fun i => task_mono _ (Nat.le_add_right _ _))
  refine ⟨d+k,y,q,?_⟩
  have e₀ : (fun j : SignedTerminal.Job F => (j.test s).bill σ (d+k)) =
      (fun j => j.t.per σ (d+k)) := funext fun i => tested_bill s i _
  rw [e₀]
  exact v.seq (t.paced _)

end NR15.Tier.Study.Record
