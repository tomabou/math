import FastLDMI.Audit.Matoya.Installed
import FastLDMI.Audit.Matoya.Interface
import FastLDMI.Execution.Full.Base

/-! # Matching the public evaluation and the charged signed replay -/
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

/-- The four richer traces refine the actual transcript of the public
algorithm. The original controller's setup is retained and paid once. -/
theorem evaluation (h : IsSkew J) {u : ExecutionLog a test n x y}
    (g : Evaluates a test J s u) :
    letI := test.equality
    ∃! r : Replay a test n x y, Linked a test J s (Operational.erase u) r ∧
      Interface J r ∧ r.Fits (limit J) ∧
      u.cost = (Operational.erase u).setup.length + r.cost := by
  letI := test.equality
  have w : Runs a test J s (Operational.erase u) :=
    (Operational.recorded (compiled_stable a) g).base
  have c : u.cost = (Operational.erase u).cost := Operational.same_cost (compiled_stable a) g
  obtain ⟨r,⟨b,d,f⟩,_⟩ := replay h w
  refine ⟨r,⟨b,Driver.interface test h b.2.1,d,c.trans f⟩,?_⟩
  exact fun _ x => ((linked_iff h).mp w).unique x.1 b

theorem installed_single (a : IntegerAlgorithm) (K : Type) [Field K] [DecidableEq K]
    (n x y : ℕ) : (calls (install (compiled a) K n x y).pages).Deterministic := by
  change (calls (Steps.numberPages (compiled a) K n x y)).Deterministic
  rw [Steps.numberPages_eq]
  exact compiled_fixed a K n x y

/-- Equality of the projected algorithm for every solution and time,
including the `none` case. The program has no inputs for a claimed
time or an optimum. -/
theorem execution (a : IntegerAlgorithm) (test : ZeroOracle z) (h : IsSkew J)
    (s : LDMI.Result n x y) (t : ℕ) :
    letI := test.equality
    let p := install (compiled a) K n x y
    Executes a test J s t ↔ ∃ r, Driver z p.pages J r ∧
      s = r.output.value ∧ t = p.events.length + r.cost := by
  letI := test.equality
  let p := install (compiled a) K n x y
  rw [executes_iff_runs a test h]
  constructor
  · rintro ⟨l,w,rfl⟩
    obtain ⟨r,⟨b,_,c⟩,_⟩ := replay h w
    exact ⟨r,b.2.1,b.2.2.1.symm,by rw [c,b.1]⟩
  · rintro ⟨r,b,rfl,rfl⟩
    refine ⟨⟨p.events,r.tape⟩,⟨rfl,b.erase test⟩,?_⟩
    exact congrArg (p.events.length + ·) b.clock.symm

end
end FastLDMI.Audit.Matoya
