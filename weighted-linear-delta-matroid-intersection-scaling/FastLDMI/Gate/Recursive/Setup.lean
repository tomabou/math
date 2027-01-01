import FastLDMI.Gate.Recursive.Ready
import FastLDMI.Gate.Sites

/-! # Actual smaller controller, with the same lower procedures on both sides -/

namespace FastLDMI.Gate.Recursive
open Numeric Numeric.Entry Global CallTree
open CallTree.Recursive (Trace Tape Event steps walk Datum block spine body frames
  chainLog chain_time solve_iff body_time wrap)
noncomputable section
set_option synthInstance.maxSize 2700
set_option maxRecDepth 4700
set_option maxHeartbeats 620000
set_option linter.unusedSectionVars false


variable {K : Type} [Field K] [DecidableEq K] {i : ℕ}
  {p q : Bank (rows i) i K} {j : Datum i K}
  {s : Raw.Bundle i K} {y : TS2.Recursive.Log i K} {t : ℕ}

open Envelope
variable {N : ℕ} {x : Concrete.Hardware}

def setup (v : x.Valid) (K : Type) [Field K] [DecidableEq K] (i : ℕ) :
    ServiceSteps.Setup (rows i) i K :=
  ⟨x,v,x.program v,size i,_,_,geometry i v.positive,(Spiral.prepare x.degree i).out,
    Roster.lowerSource v K (size i)⟩

/-- Every conforming prior supplies the same operation at this size.
In particular, this holds for each smaller call of Concrete.build. -/
theorem selected_eq (v : x.Valid) (r : Concrete.Prior x K N) (i : ℕ)
    (z : (Spiral.testSize N i).out = true) :
    selected v r i z = originalBank (setup v K i) := by
  obtain ⟨a,rfl⟩ := v
  unfold selected
  dsimp only
  rw [(r (size i) (of_decide_eq_true z) _ _ _ _ _).2 a rfl]
  have h := Concrete.refinement a (geometry i a.positive)
    (N:=size i) (K:=K) (fun j _ => Concrete.build (x:=Concrete.hardware a) ⟨a,rfl⟩ K j)
  unfold originalBank setup Roster.lowerSource
  dsimp only
  rw [h]
  rfl

theorem prepared (v : x.Valid) (r : Concrete.Prior x K N) :
    Concrete.invoke v r i j y t ↔
    ∃ k, size i < N ∧ Raw.logger (originalBank (setup v K i)) j y k ∧ t = cost x N i k := by
  rw [invoke_iff]
  constructor
  · rintro ⟨z,k,h,u⟩
    rw [selected_eq] at h
    exact ⟨k,of_decide_eq_true z,h,u⟩
  · rintro ⟨k,h,d,u⟩
    have z : (Spiral.testSize N i).out = true := decide_eq_true h
    exact ⟨z,k,by rw [selected_eq]; exact d,u⟩

theorem original (v : x.Valid) (K : Type) [Field K] [DecidableEq K] (z : size i ≤ N) :
    Ready (originalBank (setup v K i)) N := by
  obtain ⟨a,rfl⟩ := v
  unfold originalBank setup
  dsimp only
  rw [Gate.source_chosen,Concrete.equipment_eq]
  exact certified a.plan.q a.positive
    (Spiral.installed a.bounds a.positive a.sufficient
      (Concrete.verified a K (size i)) (geometry i a.positive)) z

/-- Only the current level's search is restricted. Its descendants use
the same verified prior as in the compiled logger. -/
theorem guarded (v : x.Valid) (K : Type) [Field K] [DecidableEq K] (z : size i ≤ N) :
    Ready (guardedBank (setup v K i)) N := by
  obtain ⟨a,rfl⟩ := v
  unfold guardedBank setup
  dsimp only
  rw [Gate.source_chosen,Gate.backed_eq]
  exact certified a.plan.q a.positive
    (Gate.serves a.bounds a.positive a.sufficient
      (Concrete.verified a K (size i)) (geometry i a.positive)) z

end
end FastLDMI.Gate.Recursive
