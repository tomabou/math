import FastLDMI.Audit.CallTree.Concrete
import FastLDMI.Audit.Whole.Record

/-! # Termination, uniqueness and the original asymptotics on the expanded runs -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Program
open Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}


variable {P : Program} {test : ZeroOracle z}

def elapsed (f : P.Calls test n x y) :=
  (prepareDims P.degree n x y).ticks + 1 + CallTree.total f

/-- The expansion and the shorter journal agree exactly, including setup. -/
theorem elapsed_journal (f : P.Calls test n x y) :
    elapsed f = (journal (P:=P) (test:=test) (CallTree.forget f)).total := by
  rw [elapsed,CallTree.total_eq,journal_total]

def CallsBound (P : Program) (ε C : ℝ) : Prop :=
  P.Native ∧ ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
    (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
    (∀ s t, P.Physical test J s t ↔ ∃ f : P.Calls test n x y,
      P.routed test J s f ∧ t = elapsed f) ∧
    (∃! e : LDMI.Result n x y × P.Calls test n x y, P.routed test J e.1 e.2) ∧
    ∀ s f, P.routed test J s f →
      IntegerSpec J s ∧ (elapsed f:ℝ) ≤ C * (inputSize n x y:ℝ)^(5/2+ε) *
        Real.log (2 + (maxWeight J:ℝ))

theorem PhysicallyOptimizes.with_calls {ε : ℝ} (g : P.PhysicallyOptimizes ε) (r : P.Native) :
    ∃ C : ℝ, 0 < C ∧ P.CallsBound ε C := by
  obtain ⟨C,p,t⟩ := g
  refine ⟨C,p,r,?_⟩
  intro K _ z test n x y J h
  have ex := P.physical_iff_routed test h
  obtain ⟨⟨⟨s,t⟩,v,_⟩,b⟩ := t K z test n x y J h
  obtain ⟨f,a,_⟩ := (ex s t).mp v
  refine ⟨ex,⟨(s,f),a,?_⟩,fun u e l => b _ _ ((ex u (elapsed e)).mpr ⟨e,l,rfl⟩)⟩
  rintro ⟨u,i⟩ q
  obtain ⟨e,k⟩ := routed_single r.rigid q a
  exact Prod.ext e k

open Blocking.Tree.BandInput.Swift (Reader Available)

theorem expanded_optimizes (ω : Reader) (sw : Available ω)
    (p : TS2.Plant.Code) (v : p.Valid) {ε : ℝ} (h : 0 < ε) :
    ∃ a : Concrete.Settings ω p v, ∃ C : ℝ, 0 < C ∧ (Concrete.compiled a).CallsBound ε C := by
  obtain ⟨a,r⟩ := Concrete.optimizes ω sw p v h
  exact ⟨a,r.with_calls (Concrete.compiled_native a)⟩

end
end FastLDMI.Global.Program
