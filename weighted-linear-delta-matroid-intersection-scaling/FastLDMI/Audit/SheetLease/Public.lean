import FastLDMI.Audit.SheetLease.Ledger
import FastLDMI.Execution.Full.Record

/-! # Exact equality on every public execution with the chosen data and clock -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Tier
open PrivateBatch (paid)
noncomputable section
set_option maxHeartbeats 46000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 2600

open Global Global.Concrete
open Reduction.Physical (labels)

section
variable {n x y : ℕ} {K : Type} [Field K] [DecidableEq K]

def root (P : Program) (n x y : ℕ) : 0 < rows (labels n x y) :=
  (Global.shape _ (prepareDims_chosen P.positive n x y)).vertex_pos

def plan (P : Program) (f : CallTree.Forest (P.pages K n x y)) :=
  requests n x y (root P n x y) (P.selected K n x y) f

def rest (P : Program) (f : CallTree.Forest (P.pages K n x y)) :=
  untouched n x y (root P n x y) (P.selected K n x y) f

theorem body (P : Program) (f : CallTree.Forest (P.pages K n x y)) :
    ∃ j l, Schedule P.matrices (plan P f) j l ∧
      (∀ b t, Schedule P.matrices (plan P f) b t → j = b ∧ l = t) ∧
      PrivateBatch.Layout Job.block j l ∧
      (j.map fun z => z.old.time).sum ≤ Subcalls.elapsed l ∧
      CallTree.total f = rest P f + Subcalls.elapsed l := by
  let h := selected P K n x y
  obtain ⟨j,l,d⟩ := ready h (plan P f)
  exact ⟨j,l,d,fun _ _ e => d.fixed h e,d.placed h,d.covered h,
    forest_clock n x y (root P n x y) (P.selected K n x y) f h d⟩

end

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {r : ExecutionLog a test n x y}

theorem evaluated_run (e : Evaluates a test J s r) :
    letI := test.equality
    let P := compiled a
    ∃ j l, Schedule P.matrices (plan P r.calls) j l ∧
      (∀ b t, Schedule P.matrices (plan P r.calls) b t → j = b ∧ l = t) ∧
      PrivateBatch.Layout Job.block j l ∧
      (j.map fun q => q.old.time).sum ≤ Subcalls.elapsed l ∧
      r.cost = (prepareDims P.degree n x y).ticks + 1 + (rest P r.calls + Subcalls.elapsed l) := by
  letI := test.equality
  let P := compiled a
  obtain ⟨j,l,d,u,v,b,t⟩ := body P r.calls
  have ok : P.Stable := compiled_stable a
  have q : Operational.Detailed P test J s (Operational.erase r) r :=
    (Operational.detailed_iff ok).mpr ⟨e,rfl⟩
  have k : r.cost = r.clock := q.events.symm.trans q.paid
  refine ⟨j,l,d,u,v,b,?_⟩
  rw [k,Global.Program.Transcript.clocks ok e]
  exact congrArg ((prepareDims P.degree n x y).ticks + 1 + ·) t


end
end FastLDMI.Audit.SheetLease
