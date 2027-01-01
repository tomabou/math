import FastLDMI.Audit.CallTree.Physical

/-! # Complete expanded action execution for every skew input -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Program
open Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}


/-- An exact journal, generated through the nested action syntax. Only
local Pulse routines and individual typed service calls remain as blocks. -/
def Complete (P : Program) (ε C : ℝ) : Prop :=
  P.Stable ∧ P.Native ∧ ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
    (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
    (∀ s t, P.Physical test J s t ↔ ∃ r, P.executes test J s r ∧ t = r.clock) ∧
    (∃! o : LDMI.Result n x y × P.Transcript test n x y, P.executes test J o.1 o.2) ∧
    ∀ s r, P.executes test J s r →
      IntegerSpec J s ∧ (r.clock:ℝ) ≤ C * (inputSize n x y:ℝ)^(5/2+ε) *
        Real.log (2 + (maxWeight J:ℝ))

theorem CallsBound.complete {P : Program} {ε C : ℝ}
    (a : P.CallsBound ε C) (d : P.Stable) : P.Complete ε C := by
  refine ⟨d,a.1,?_⟩
  intro K _ z test n x y J h
  letI := test.equality
  obtain ⟨_,⟨⟨s,f⟩,u,_⟩,b⟩ := a.2 K z test n x y J h
  obtain ⟨l,g,_⟩ := CallTree.Handler.plays (P.installs K n x y) f
  let r : P.Transcript test n x y := ⟨f,l⟩
  have t : P.executes test J s r := ⟨u,g⟩
  refine ⟨physical_iff_executes d test h,⟨(s,r),t,?_⟩,?_⟩
  · rintro ⟨v,i⟩ w
    obtain ⟨e,p⟩ := executes_single d a.1.rigid w t
    exact Prod.ext e p
  · intro s r u
    rw [Transcript.clocks d u]
    exact b s r.calls u.1

open Blocking.Tree.BandInput.Swift (Reader Available)

theorem transcript_optimizes (ω : Reader) (sw : Available ω)
    (p : TS2.Plant.Code) (v : p.Valid) {ε : ℝ} (h : 0 < ε) :
    ∃ a : Concrete.Settings ω p v, ∃ C : ℝ, 0 < C ∧ (Concrete.compiled a).Complete ε C := by
  obtain ⟨a,c,d,b⟩ := expanded_optimizes ω sw p v h
  exact ⟨a,c,d,b.complete (Concrete.compiled_stable a)⟩

end
end FastLDMI.Global.Program
