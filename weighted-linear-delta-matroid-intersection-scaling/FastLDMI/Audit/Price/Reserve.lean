import FastLDMI.Audit.Price.Control
import FastLDMI.Audit.Price.Interface

/-! # Projecting the public trace onto its unique inner scaling program -/

open LDMI
namespace FastLDMI.Audit.Price
open Envelope Reduction Reduction.Physical Whole
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [DecidableEq K] {n x y W : ℕ}
open Scaling.DigitSteps
open Global Global.Concrete Numeric Numeric.Dispatch History
open Reduction.Padding.Edit
variable {q : Core n x y K} {J : IntegerInput n x y K}
    {P : Parity n x y K} {c : Costs n x y}
    {l : Tape (calls (seat n x y q))}

theorem reserve (ok : Appropriate n x y q)
    {A : X n x y K} {b : Bits n x y}
    (h : script (reservedScript (seat n x y q)) (A,dim n x y,c) b l) :
    ∃ log, Scaling.DigitSteps.execute
      (Scaling.Driver.optimizer (Raw.routines (Logger.room _) q))
      (A,q.n,c) b log ∧ control l = keys log := by
  obtain ⟨j,r,rfl⟩ := h
  unfold reservedScript at r
  rw [Scaling.DigitSteps.execute] at r
  obtain ⟨a,u,t,e,g,rfl⟩ := r
  rw [Scaling.DigitSteps.execute] at e
  have eq : a = (A,(q.n : ℤ),c) := by
    rw [e.1,(eval_spec _ _).1,ok.dimension,Nat.cast_mul]
    rfl
  rw [eq] at g
  refine ⟨t,g,?_⟩
  rw [control_inner,keys_append,keys_append,e.2,keys_embed,keys_pass,List.nil_append,List.nil_append]

theorem core_pass (ok : Appropriate n x y q) (prices : ∀ j, values P j = (c j : ℚ))
    {b : Selection n x y} (r : pass (seat n x y q) P b l) :
    ∃ ans log, Scaling.DigitSteps.execute
      (Scaling.Driver.optimizer (Raw.routines (Logger.room _) q))
      (matrix P,q.n,c) ans log ∧ control l = keys log := by
  unfold pass at r
  obtain ⟨_,s,u⟩ := control_one r
  obtain ⟨a,ans,t,e,g,z⟩ := control_splice s
  let w := shape K n x y
  let src : Scaling.Arg (X n x y K) (labels n x y) := (matrix P,dim n x y,c)
  have same : a.value.2 = Reduction.Signed.rational src := by
    rw [(LDMI.Code.limits e).1]
    dsimp only
    rw [dimension_one,Shape.prices_one]
    exact Prod.ext rfl (Prod.ext rfl (funext prices))
  unfold feed at g
  rw [payload_valid same] at g
  obtain ⟨log,run,eq⟩ := reserve ok g
  exact ⟨ans,log,run,u.trans (z.trans eq)⟩

theorem core_outer (ok : Appropriate n x y q) (prices : ∀ j, values (problem J) j = (c j : ℚ))
    {s : LDMI.Result n x y} (r : outer (seat n x y q) J s l) :
    ∃ ans log, Scaling.DigitSteps.execute
      (Scaling.Driver.optimizer (Raw.routines (Logger.room _) q))
      (matrix (problem J),q.n,c) ans log ∧ control l = keys log := by
  unfold outer at r
  obtain ⟨a,_,_,e,g,z⟩ := control_splice r
  rw [(LDMI.Code.limits e).1] at g
  rw [z]
  exact core_pass ok prices g

end
end FastLDMI.Audit.Price
