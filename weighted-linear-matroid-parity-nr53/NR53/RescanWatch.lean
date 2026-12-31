import NR53.RescanNext
import NR53.RivalStage
import NR53.RescanObserve

/-! Closure of one same-price session. No implicit extension of a cutoff to an optimum is needed. The exit certificate separates a maximal tie from a paid observation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}

/-! Attach actual exit masks and the fixed set of observed IDs to the mathematical session ledger. -/
section
open NR53.Interval.Restarting
variable {c : Fin a.1.2 → ℤ} {n : ℕ}

def snapshot (a : Settings) (s : State F) (L : Prices a.1.1 h) (l : ℕ) :
    Snapshot a.1.1 a.1.2 h := ⟨selected a s,live a s,marked a,L,l⟩

def finish (a : Settings) (s : State F) (L : Prices a.1.1 h) (l : ℕ) :
    Snapshot a.1.1 a.1.2 h :=
  ⟨selected a s,live a s,chosen a.1.2 (fresh a s),L,l⟩

def changes (a : Settings) (s : State F) : Counts :=
  let Z := chosen a.1.2 (fresh a s)
  ⟨0,0,(Z \ marked a).card,(marked a \ Z).card,0⟩

/-! A terminal result stays exhaustive after observation, or the observation corrects at least one radius of mark errors. Both bounds use the real changes in the output mask. -/
theorem adjusted :
    Observe (selected a s) (marked a) (chosen a.1.2 (fresh a s)) := by
  rw [fresh_correct]
  have t : Observe (selected a s) (marked a) (marked a) := by simp [Observe]
  unfold repair
  split
  · split
    · exact observe_align _ _ _
    · exact t
  · exact t

theorem triggered (u : a.2.1.1^5 ≤ a.2.1.2) (m : radius a ≤ errorCount a s) :
    coins (changes a s) = errorCount a s := by
  unfold changes coins
  rw [fresh_correct,ite_eq_left u]
  change marks (marked a) (repair (selected a s) (marked a) (visible a) (radius a)) =
    errorCount a s
  unfold errorCount at m ⊢
  rw [pay,exceed,ite_eq_left m]

end

end NR53.Branched.Rescan
