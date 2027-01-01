import FastLDMI.Audit.Matoya.Public
import FastLDMI.Audit.Matoya.Offsets

/-!
# Native replay of the four Matoya reductions

The outer programs use the integer instructions in
`FastLDMI.Audit.Matoya.Atom`, ordinary one-slot addresses, and numeric
cursors for both tables and scans. All integer operands are bounded
and the two array handoffs already have integer slots. `Interface`
checks the actual alternating extension, retained data, signed input,
and decoding. `evaluation` also relates every public `Evaluates` trace
to this execution with exactly the same total charge.

The middle script and setup are the same ones as in the main proof.
This file refines the reduction steps. It never changes their clocks
and does not run the slow optimization algorithm in the source package.
-/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

open Global.Concrete Operational

set_option maxHeartbeats 760000
set_option maxRecDepth 3800

theorem integer_replay (ε : ℝ) (hε : 0 < ε) :
    ∃ a : IntegerAlgorithm, ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] (z : K → Bool) (test : ZeroOracle z)
      (n x y : ℕ) (J : IntegerInput n x y K), IsSkew J →
      letI := test.equality
      let p := install (compiled a) K n x y
      (∃! r, Driver z p.pages J r) ∧
      (∀ s t, Executes a test J s t ↔ ∃ r, Driver z p.pages J r ∧
        s = r.output.value ∧ t = p.events.length + r.cost) ∧
      ∀ r, Driver z p.pages J r →
        IntegerSpec J r.output.value ∧ Interface J r ∧ r.Fits (limit J) ∧
        ((p.events.length+r.cost : ℕ) : ℝ) ≤
          C * ((n + x + y + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2 + ε) *
            Real.log (2 + (maxWeight J : ℝ)) := by
  obtain ⟨a,C,c,q⟩ := integer_five_halves ε hε
  refine ⟨a,C,c,?_⟩
  intro K _ z test n x y J h
  letI := test.equality
  have f := execution a test h
  obtain ⟨⟨⟨s,t⟩,g,_⟩,ok⟩ := q K z test n x y J h
  obtain ⟨u,d,_,_⟩ := (f s t).mp g
  have fixed := installed_single a K n x y
  refine ⟨⟨u,d,fun _ w => Driver.unique fixed w d⟩,f,?_⟩
  intro r w
  obtain ⟨i,b⟩ := ok _ _ ((f _ _).mpr ⟨r,w,rfl,rfl⟩)
  obtain ⟨r',w',_,_,o⟩ := produce test h (w.erase test)
  exact ⟨i,w.interface test h,Driver.unique fixed w' w ▸ o,b⟩

end FastLDMI.Audit.Matoya
