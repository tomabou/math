import NR15.Flag.StrokeIssue
import NR15.Flag.StrokeMeter

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Stroke
open NR53 NR53.Branched NR53.Branched.Events NR53.Forest
open NR53.Front NR53.Phys NR53.Phys.Uncut
open NR15.Flag.Decision (chosen lift)
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {δ : ℝ}
    {Z : I → Branched.Job F} {M D B : I → ℕ} {V : I → RankedGrid F}


structure Launched (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (f : Fin n → Fin n)
    (z : Branched.Job F) (v : RankedGrid F) (b m : ℕ) : Prop where
  length : Window.axes z.2 = n
  cue : Window.Cued z v (Window.height z b) (Window.columns z b) b
  choice : Decided z m
  duration : chosen z m ≤ m
  send : Allotted n A f (clock z m) v

variable {n : I → ℕ}
    {A : (i : I) → Matrix (Fin (n i)) (Fin (n i)) F}
    {f : (i : I) → Fin (n i) → Fin (n i)}
    (e : ∀ i, Launched (n i) (A i) (f i) (Z i) (V i) (B i) (M i))
include e

theorem paid_ride (d : 0 < δ) :
    ∃ Y : I → Cabinet F × Grid F,
      Paid F (fun i => source (Z i) (V i) (B i) (M i))
        (fun i => (proposal (Z i) (M i),Y i)) (fun i => invoice δ (Z i) (B i) (M i)) ∧
      ∀ i, LayerCompleted (A i) (f i) (clock (Z i) (M i)) (Y i) := by
  let T i := invoice δ (Z i) (B i) (M i)
  let K i := Window.height (Z i) (B i)
  let N i := Window.columns (Z i) (B i)
  let x i := clock (Z i) (M i)
  have h (i) : Padding (x i).1.1.1.1.1.2 (n i) (K i) (N i) (B i) := by
    rw [← (e i).length]
    exact (e i).cue.fit
  obtain ⟨Y,p,r⟩ := paid_move d (fun i => (e i).send) h
  have l (i) : moveTime δ (K i) (N i) (B i) (Timeline.steps (x i)) ≤ T i := by
    refine le_trans (moveTime_mono _ _ _ _ ((Timeline.steps_le _).trans ?_))
      (le_add_of_nonneg_left ((readyWork Z).budget.nonneg i))
    change 2*chosen (Z i) (M i) ≤ 4*M i+2
    have a := (e i).duration
    omega
  refine ⟨Y,(paid_proposal (fun i => (e i).cue) d (fun i => (e i).choice)).pair ?_,r⟩
  have a := paid_issue (fun i => (e i).cue) (fun i => (e i).choice) d
  refine (a.congr ?_).seq (p.mono l)
  intro i
  rw [← (e i).length]
  rfl

end NR15.Flag.Stroke
