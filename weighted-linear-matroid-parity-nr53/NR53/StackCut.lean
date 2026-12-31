import NR53.OldGates

/-! Truncated simultaneous readout when the search starts with an old forest. The old price magnitude and the full list of untested prices do not enter this deadline. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Stages Wedge
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H}
  {x x' : Cabinet F} {P : H → FamilyOut F (Fin n)} {i j : Fin n}
  {f : Fin n → Prop} {m : Fin n → Fin n} {Z : Finset (Fin n)}

variable {L M k : ℕ}

theorem Stacked.cut [Fintype H] (q : Stacked R x P) (b : k < x.1.2.1)
    (low : ∀ i, trialRow n x.1 k i ≠ 0 → -(M:ℤ) ≤ evalAt n x.1.1.1.2 i - x.1.1.2.1)
    (duration : M+L+2 ≤ leftTime x) :
    CutResult (fees R P (trialRow n x.1 k)) L (verdict x L k) := by
  have j := walk q
  have u : k < (endBlock n L (conclude x).1).1.1 := by
    change k < (conclude x).1.2.1
    rwa [j.finished.2.1]
  have m : Trials.Good (fun z => fees R P (trialRow n x.1 k) z ∧ z ≤ L) (verdict x L k) := by
    rw [verdict,q.root.data.length]
    by_cases e : trialRow n x.1 k = 0
    · exact Trials.blank u (j.zero b e) (fun z h => zero_fees e z h.1)
    obtain ⟨r,a⟩ := bid_exists (evalAt n x.1.1.1.2) x.1.1.2.1 e
    obtain ⟨v,t,l⟩ := j.transport b a
    obtain ⟨i,y,f⟩ := a.2
    exact Trials.truncated u t l ((low i y).trans f.ge) duration
  refine ⟨m.1,fun h => ?_⟩
  obtain ⟨⟨a,t⟩,l⟩ := m.2 h
  refine ⟨⟨a,fun w g => ?_⟩,t⟩
  by_cases v : w ≤ L
  · exact l _ ⟨g,v⟩
  · exact t.trans (le_of_not_ge v)

end NR53.Front
