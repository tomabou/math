import FastLDMI.Audit.Matoya.Outer
import FastLDMI.Complete

/-! # Native unbounded execution before and after the installed signed solver -/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

open Global Global.Concrete Operational Reduction.Physical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 3800
variable {n x y : ℕ} [Field K] {z : K → Bool} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {a : IntegerAlgorithm}
    {s : LDMI.Result n x y} {l : RunLog a test n x y}

abbrev Replay (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ) :=
  letI := test.equality
  Bundle (install (compiled a) K n x y).pages

/-- The same supplied program and setup, with explicit integer slots
at the boundaries of the four LDMI programs. No requirement on the
correctness or the cost of the answer occurs in this definition. -/
def Linked (a : IntegerAlgorithm) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (l : RunLog a test n x y) (r : Replay a test n x y) :=
  letI := test.equality
  let p := install (compiled a) K n x y
  l.setup = p.events ∧ Driver z p.pages J r ∧ r.output.value = s ∧ r.tape = l.tape

theorem linked_iff (h : IsSkew J) :
    Runs a test J s l ↔ ∃! r, Linked a test J s l r := by
  letI := test.equality
  let p := install (compiled a) K n x y
  constructor
  · intro w
    obtain ⟨r,b,c,t,_⟩ := produce (v := p.pages) test h w.2
    refine ⟨r,⟨w.1,b,c,t⟩,?_⟩
    have d : (calls (Steps.numberPages (compiled a) K n x y)).Deterministic := by
      rw [Steps.numberPages_eq]
      exact compiled_fixed a K n x y
    exact fun _ g => Driver.unique d g.2.1 b
  · rintro ⟨r,⟨f,b,e,t⟩,_⟩
    refine ⟨f,?_⟩
    rw [← e,← t]
    exact b.erase test

theorem replay (h : IsSkew J) (w : Runs a test J s l) :
    letI := test.equality
    ∃! r : Replay a test n x y, Linked a test J s l r ∧
      r.Fits (limit J) ∧ l.cost = l.setup.length + r.cost := by
  letI := test.equality
  let p := install (compiled a) K n x y
  obtain ⟨r,b,c,t,u⟩ := produce (v := p.pages) test h w.2
  have e : Linked a test J s l r := ⟨w.1,b,c,t⟩
  refine ⟨r,⟨e,u,?_⟩,fun _ q => ((linked_iff h).mp w).unique q.1 e⟩
  rw [Transcript.cost,← t,b.clock]

end
end FastLDMI.Audit.Matoya
