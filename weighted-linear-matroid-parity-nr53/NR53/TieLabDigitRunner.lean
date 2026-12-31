import NR53.TieLabDigitOpening
import NR53.CountBounds
import NR53.HeightFactor

/-! Capacity of the initial empty dictionary and the numerical labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}
variable (t : Phase.Trial F)
    (e : Guard.Kit F δ) (z : Solver F δ)

theorem dimensions :
    height (board t).2 ≤ 2*t.task.1.rows ∧ width (board t).2 ≤ 2*spanSize t.task.1 :=
  ⟨t.slots.2.1,t.slots.2.2.1⟩

theorem initial_room :
    Rescan.Room (cfg t.task (root t) (board t)) (board t).2 (span t) := by
  obtain ⟨a,d⟩ := dimensions t
  have c := (root_scope t).total
  have l := root_ge t
  have g := span_eq t
  have q := t.starts.pos
  change width (board t).2 ≤ 2*(t.task.1.rows+2*t.task.1.pairs) at d
  constructor <;> (try simp only [cfg]) <;> omega

theorem initial_sums : Rounds.Summed (board t).2.2.1.1 :=
  (Rounds.Sweep.entry t.starts).sums

theorem initial_depth : Feed.DepthFit (board t).2 (span t) := by
  have e : Restart.Short (board t).2.2.1.1 0 := fun i _ => le_rfl
  have d := Rounds.depth_total e
  rw [mul_zero] at d
  exact (logFactor_mono (d.trans (Nat.zero_le (span t)))).trans
    (Nat.le_mul_of_pos_left _ (by decide))

/-! The blank dictionary satisfies both observation hypotheses. -/
section
open Phys.Reader

theorem initial_light : Rescan.Light (board t).2 (span t) := by
  have r := (initial_full t).reader_ready (initial_sums t)
  exact (tickets_le _).trans ((Collect.Rapid.Good.count r).trans_le
    ((Rounds.nothing_held t.task).trans_le (Nat.zero_le _)))

theorem initial_good :
    Good t.task (weights t) (root t) (span t) (board t) :=
  ⟨initial_ready t,initial_full t,(Rounds.initial t.starts).ordered,
    initial_sums t,initial_room t,initial_light t,initial_depth t,initial_oriented t⟩

end

/-! Initialize and certify the terminal panel of each active digit. -/
def first : Runner F :=
  ⟨t.task,weights t,root t,span t,
    ⟨board t,root_scope t,initial_good t,initial_origin t,span_enough t⟩⟩

def last := (first t).finished e z

theorem good_last :
    Good t.task (weights t) (root t) (span t) (last t e z) :=
  (first t).good e z

theorem done_last :
    (view t.task (last t e z)).live = ∅ :=
  (first t).terminal e z

end NR53.Branched.Rescan.Outer
