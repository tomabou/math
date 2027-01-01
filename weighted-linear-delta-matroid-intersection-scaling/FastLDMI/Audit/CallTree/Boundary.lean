import FastLDMI.Audit.CallTree.Flatten
import FastLDMI.Audit.Whole.Public

/-! # An exact expansion at the public boundary -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Program
open Envelope Reduction Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}


def Rigid (P : Program) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (n x y : ℕ), CallTree.Rigid (P.pages K n x y)

theorem Rigid.fixed {P : Program} (r : P.Rigid) : P.Fixed :=
  fun K _ _ n x y => (r K n x y).fixed

abbrev Calls (P : Program) (test : ZeroOracle z) (n x y : ℕ) :=
  letI := test.equality
  CallTree.Forest (P.pages K n x y)

def routed (P : Program) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (f : P.Calls test n x y) :=
  P.body test J s (CallTree.forget f)

theorem physical_iff_routed (P : Program) (test : ZeroOracle z)
    {J : IntegerInput n x y K} (h : IsSkew J) (s : LDMI.Result n x y) (t : ℕ) :
    P.Physical test J s t ↔ ∃ f : P.Calls test n x y, P.routed test J s f ∧
      t = (prepareDims P.degree n x y).ticks + 1 + CallTree.total f := by
  rw [physical_iff_body P test h]
  constructor
  · rintro ⟨l,a,b⟩
    obtain ⟨f,rfl⟩ := CallTree.expand l
    exact ⟨f,a,by rw [CallTree.total_eq]; exact b⟩
  · rintro ⟨f,a,b⟩
    rw [CallTree.total_eq] at b
    exact ⟨_,a,b⟩

theorem routed_single {P : Program} (r : P.Rigid) {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y} {i j : P.Calls test n x y}
    (a : P.routed test J s i) (b : P.routed test J t j) : s = t ∧ i = j := by
  letI := test.equality
  obtain ⟨u,v⟩ := body_single r.fixed a b
  exact ⟨u,(r K n x y).flat v⟩

end
end FastLDMI.Global.Program
