import FastLDMI.Audit.Whole.Record
import FastLDMI.Audit.Whole.Fixed

/-! # Unique public journal and inherited correctness and complexity -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Program
open Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}


/-- Every skew input has a unique answer together with its entire log.
The public result and time can be recovered exactly from that execution. -/
def JournalBound (P : Program) (ε C : ℝ) : Prop :=
  ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
    (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
    (∀ s t, P.Physical test J s t ↔ ∃ r, P.recorded test J s r ∧ t = r.total) ∧
    (∃! e : LDMI.Result n x y × P.Journal test n x y, P.recorded test J e.1 e.2) ∧
    ∀ s r, P.recorded test J s r →
      IntegerSpec J s ∧ (r.total:ℝ) ≤ C * (inputSize n x y:ℝ)^(5/2+ε) *
        Real.log (2 + (maxWeight J:ℝ))

/-- Preserve the program and the constant of the main theorem. -/
theorem with_journal {P : Program} (d : P.Fixed) {ε C : ℝ}
    (g : ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
        (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
        (∃! o : LDMI.Result n x y × ℕ, P.Physical test J o.1 o.2) ∧
          ∀ s t, P.Physical test J s t →
            IntegerSpec J s ∧ (t:ℝ) ≤ C * (inputSize n x y:ℝ)^(5/2+ε) *
              Real.log (2 + (maxWeight J:ℝ))) :
    P.JournalBound ε C := by
  intro K _ z test n x y J h
  have expand := P.physical_iff_recorded test h
  obtain ⟨⟨⟨s,t⟩,v,_⟩,b⟩ := g K z test n x y J h
  obtain ⟨l,r,_⟩ := (expand s t).mp v
  refine ⟨expand,⟨(s,l),r,?_⟩,fun a i e => b _ _ ((expand a i.total).mpr ⟨i,e,rfl⟩)⟩
  rintro ⟨u,i⟩ e
  obtain ⟨e,f⟩ := recorded_single d e r
  exact Prod.ext e f

theorem PhysicallyOptimizes.with_journal {P : Program} {ε : ℝ}
    (g : P.PhysicallyOptimizes ε) (d : P.Fixed) :
    ∃ C : ℝ, 0 < C ∧ P.JournalBound ε C := by
  obtain ⟨C,p,r⟩ := g
  exact ⟨C,p,Program.with_journal d r⟩

end
end FastLDMI.Global.Program
