import FastLDMI.Execution.ScalarBound.Reserve
import FastLDMI.Execution.ScalarBound.Tape
import FastLDMI.Audit.Whole.Pass

/-! # Transferring the bounds to the input computed by the padding program -/

open LDMI
namespace FastLDMI.Scaling.ScalarBound
open DigitSteps Driver Driver.Shield Envelope Reduction Reduction.Physical Whole
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 280000

variable {K : Type} [Field K] {n x y W b : Nat}

theorem reserved_range (v : Backend n x y K) (pos : 0 < v.multiplier)
    {A : X n x y K} {c : Costs n x y}
    (h : ∀ i, (c i).natAbs ≤ sourceBound (dim n x y) W)
    {d : Bits n x y} {l : Tape (calls v)}
    (e : script (reservedScript v) (A,dim n x y,c) d l) :
    protects (limit (v.multiplier * dim n x y) W) l := by
  obtain ⟨j,r,rfl⟩ := e
  exact protects.inner (reserve_program (P:=calls v) A (dim_pos n x y) pos v.small h r)

variable [DecidableEq K]

theorem pass_range (v : Backend n x y K) (pos : 0 < v.multiplier)
    {p : Parity n x y K} (hp : Valid p W)
    {d : Selection n x y} {l : Tape (calls v)} (r : Whole.pass v p d l) :
    protects (limit (v.multiplier * dim n x y) W) l := by
  unfold Whole.pass at r
  obtain ⟨i,g,rfl⟩ := r
  refine protects.both (protects.inner (guarded.join ?_ (guarded.one trivial))) ?_
  · exact guarded.localOps (Safe.num.pair Safe.src)
  have e : ((eval (Signed.one _) p).value.1 : ℚ) = 1 := by
    rw [(eval_spec _ _).1]
    exact Int.cast_one
  rw [e] at g
  obtain ⟨a,z,j,_,t,f,_,_,rfl⟩ := g
  obtain ⟨_,_,u,yv⟩ := prep_slots hp t
  unfold feed at f
  have eq : payload a.value.2 =
      ((payload a.value.2).1,(dim n x y : ℤ),(payload a.value.2).2.2) :=
    Prod.ext rfl (Prod.ext u rfl)
  rw [eq] at f
  exact (reserved_range v pos (W:=W) yv.bounded f).join _ _

end

end FastLDMI.Scaling.ScalarBound

