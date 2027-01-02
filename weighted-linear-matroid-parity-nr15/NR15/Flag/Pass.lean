import NR15.Flag.Wire

/-! Short common moves and bounded queries, charged to a single
window with no logarithmic search over the integer cap. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Consent
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {t : Digit.Stage F}
  {s : Digit.Frame F} {v : RankedGrid F} {b M : ℕ} {δ : ℝ}

def invoice (δ : ℝ) (t : Digit.Stage F) (s : Digit.Frame F) (b M : ℕ) :=
  let x := job t s
  Window.fee δ x (Window.height x b) (Window.columns x b) b M

def output (t : Digit.Stage F) (s : Digit.Frame F) (M : ℕ) (w : Grid F) :=
  (Motion.horizon (plan t s M),Motion.output (plan t s M) w)

theorem Board.bill (a : Board t s b M v) :
    Motion.bill δ (plan t s M) b ≤ invoice δ t s b M := by
  have e : Motion.horizon (plan t s M) ≤ M := min_le_left ..
  exact (moveTime_mono δ (Window.height (job t s) b) (Window.columns (job t s) b) b
      (show 2*Motion.horizon (plan t s M) ≤ 4*M+2 by omega)).trans
    (le_add_of_nonneg_left ((readyWork id).budget.nonneg _))

section
variable {T : I → Digit.Stage F} {X : I → Digit.Frame F} {V : I → RankedGrid F}
  {B Q : I → ℕ} (d : 0 < δ) (a : ∀ i, Board (T i) (X i) (B i) (Q i) (V i))
include d a

theorem paid_request :
    Paid F (fun i => input (T i) (X i) (B i) (Q i) (V i))
      (fun i => Motion.request (plan (T i) (X i) (Q i)) (B i) (V i))
      (fun i => invoice δ (T i) (X i) (B i) (Q i)) := by
  let j i := job (T i) (X i)
  let D i := invoice δ (T i) (X i) (B i) (Q i)
  have l i : work (j i) ≤ D i := Window.work_le .. 
  have h := (readyWork j).budget.grow l
  have w := Paid.input (F:=F) (a:=fun i => input (T i) (X i) (B i) (Q i) (V i)) (T:=D)
  have z := w.fst.fst.seq ((paid_job T X).mono l)
  have c := (z.pair (w.fst.snd.pair w.snd.fst)).seq (Window.fixed_sizes j V B h)
  have k := (c.pair w.snd.snd).seq (Window.query j V (fun i => Window.height (j i) (B i))
    (fun i => Window.columns (j i) (B i)) B Q)
  have m := k.seq (Window.paid_measure (fun i => (a i).setup) (fun i => (a i).order) d)
  have y := (z.pair (w.snd.snd.pair m)).seq
    ((Decision.paid_choose (fun i => (a i).exact)).mono l)
  exact ((z.fst.fst.fst.pair y).pair w.fst.fst.snd).pair (w.snd.fst.pair w.fst.snd)

theorem paid_pass :
    ∃ W : I → Grid F,
      (∀ i, Window.Stored (Motion.endAt (plan (T i) (X i) (Q i))) (W i)) ∧
      Paid F (fun i => input (T i) (X i) (B i) (Q i) (V i))
        (fun i => output (T i) (X i) (Q i) (W i))
        (fun i => invoice δ (T i) (X i) (B i) (Q i)) := by
  obtain ⟨W,p,g⟩ := Motion.paid_result d (fun i => (a i).launch)
  have q := paid_request d a
  exact ⟨W,p,q.fst.fst.snd.fst.pair (q.seq (g.mono (fun i => (a i).bill)))⟩

end
end NR15.Flag.Consent
