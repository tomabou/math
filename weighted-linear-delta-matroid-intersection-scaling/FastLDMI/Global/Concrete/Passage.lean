import FastLDMI.Global.Concrete.NoPacking
import FastLDMI.Numeric.Entry

/-! # Exposing the precise scaling trace of the reduction -/

namespace FastLDMI.Reduction.Physical
open LDMI Finset Padding.Edit
noncomputable section
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 800000
variable {K S : Type} {n x y t m W k : ℕ} [Field K] [DecidableEq K]

def elapsed (P : Parity n x y K) (b : Bits n x y) (s : ℕ) :=
  let w := shape K n x y
  Splice.duration w.prepare.code w.finish.code (1,P) b s + 5

/-- Both views of a weight refer to the same exact scalar. The time here
includes the two quadratic wrappers, the saved reference and `withOne`. -/
theorem stage_iff {r : Stage n x y K} {P : Parity n x y K}
    {c : Costs n x y} {g : Selection n x y} (e : ∀ i, values P i = (c i : ℚ)) :
    stage r P g t ↔ ∃ b s, r (matrix P,dim n x y,c) b s ∧
      g = decodeBits P b ∧ t = elapsed P b s := by
  let w := shape K n x y
  let z : Scaling.Arg (X n x y K) (labels n x y) := (matrix P,dim n x y,c)
  have h : (matrix P,Shape.dimension (t := terms n x y) (i := labels n x y) 1,
      w.priceArray 1 P) = Signed.rational z := by
    rw [dimension_one,w.prices_one]
    exact Prod.ext rfl (Prod.ext rfl (funext e))
  unfold stage
  rw [Signed.withOne_iff]
  have d (a : ℕ) : Splice.exec w.prepare.code w.finish.code (Signed.view r) (1,P) g a ↔
      ∃ b s, r z b s ∧ g = decodeBits P b ∧
        a = Splice.duration w.prepare.code w.finish.code (1,P) b s := by
    rw [Splice.exec_iff]
    refine exists_congr fun b => exists_congr fun s => ?_
    change Signed.view r (matrix P,Shape.dimension (t := terms n x y) (i := labels n x y) 1,
      w.priceArray 1 P) b s ∧ g = decodeBits P b ∧ _ ↔ _
    rw [h,Signed.view_iff]
  constructor
  · rintro ⟨a,b,rfl⟩
    obtain ⟨y,s,u,i,rfl⟩ := (d a).mp b
    exact ⟨y,s,u,i,rfl⟩
  rintro ⟨b,s,a,i,rfl⟩
  exact ⟨_,(d _).mpr ⟨b,s,a,i,rfl⟩,rfl⟩

open Numeric.Dispatch

omit [Field K] [DecidableEq K] in
theorem reserved_trace (C : Entries t m (labels n x y) (X n x y K) S)
    (E : Engine t m (I n x y) K S) (A : X n x y K) (small : k ≤ 256)
    (pos : 0 < k) {c : Costs n x y} (hc : ∀ i, (c i).natAbs ≤ Scaling.sourceBound (dim n x y) W)
    {b : Bits n x y} {s : ℕ} :
    reserved C E k small (A,dim n x y,c) b s ↔
    ∃ z u, Scaling.Driver.Shield.checked (k*dim n x y) W c (C.program E)
      (A,((k*dim n x y : ℕ) : ℤ),c) z u ∧ b = z.1 ∧ s = 22 + (u+1+1) + 1 := by
  have fit (i : I n x y) : (c i).natAbs ≤ Scaling.sourceBound (k*dim n x y) W :=
    (hc i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ pos)) _)
  have a := Nat.mul_pos pos (dim_pos n x y)
  constructor
  · rintro ⟨v,l,r,⟨rfl,rfl⟩,z,rfl⟩
    simp only [←Nat.cast_mul] at z
    obtain ⟨p,i,_,u,⟨rfl,rfl⟩,rfl⟩ := z
    exact ⟨p,i,(Scaling.Driver.Shield.exact_run a fit).mp u,rfl,rfl⟩
  rintro ⟨p,i,u,rfl,rfl⟩
  refine ⟨_,_,_,⟨rfl,rfl⟩,?_,rfl⟩
  simp only [←Nat.cast_mul]
  exact ⟨p,i,_,(Scaling.Driver.Shield.exact_run a fit).mpr u,⟨rfl,rfl⟩,rfl⟩

end
end FastLDMI.Reduction.Physical
