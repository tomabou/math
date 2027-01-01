import FastLDMI.Global.Concrete.Passage
import FastLDMI.Envelope.Storage

/-! # A clock-preserving expansion of the complete driver -/

namespace FastLDMI.Reduction.Physical
open LDMI Finset Padding.Edit
noncomputable section
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 800000
variable {K S : Type} {n x y t m W k : ℕ} [Field K] [DecidableEq K]

open FastLDMI.Envelope

/-- The middle digit program at precisely the dimensions chosen by
the controller. -/
def calls (v : Backend n x y K) :=
  (v.storage.entries v.height).program v.engine

def audit (v : Backend n x y K) (J : IntegerInput n x y K) (c : Costs n x y)
    (s : LDMI.Result n x y) (t : ℕ) : Prop :=
  let N := v.multiplier * dim n x y
  let p := problem J
  ∃ z u, Scaling.Driver.Shield.checked N (maxWeight J) c (calls v) (matrix p,N,c) z u ∧
    s = output J (decodeBits p z.1) ∧
    t = duration J (decodeBits p z.1) (elapsed p z.1 (22+(u+1+1)+1))

/-- Equality for every output and every time. The input prescriptions
on `c` are assertions about the actual value produced in the passage to
an integral problem. They are absent from the controller. -/
theorem audit_iff (v : Backend n x y K) (pos : 0 < v.multiplier)
    (J : IntegerInput n x y K) (c : Costs n x y) (e : ∀ i, values (problem J) i = (c i : ℚ))
    (hc : ∀ i, (c i).natAbs ≤ Scaling.sourceBound (dim n x y) (maxWeight J))
    (s : LDMI.Result n x y) (u : ℕ) :
    Reduction.Exec v.task J s u ↔ audit v J c s u := by
  rw [Reduction.exec_iff]
  have g (b : Bits n x y) (k : ℕ) := reserved_trace (b:=b) (s:=k) (v.storage.entries v.height) v.engine (matrix (problem J))
    v.small pos hc
  constructor
  · rintro ⟨b,j,a,rfl,rfl⟩
    obtain ⟨r,k,t,rfl,rfl⟩ := (stage_iff e).mp a
    obtain ⟨z,l,h,rfl,rfl⟩ := (g r k).mp t
    exact ⟨z,l,h,rfl,rfl⟩
  rintro ⟨z,l,h,rfl,rfl⟩
  exact ⟨_,_,(stage_iff e).mpr ⟨_,_,(g z.1 (22+(l+1+1)+1)).mpr ⟨z,l,h,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩

end
end FastLDMI.Reduction.Physical
