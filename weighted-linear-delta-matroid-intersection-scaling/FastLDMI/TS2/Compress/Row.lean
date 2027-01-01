import FastLDMI.TS2.Compress.Test

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Compress

open Port
open Star (unitVec target)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {B : Matrix V V K} {f y x b : V → K} {p r h i j : V}
    {t d J R : Finset V} {s : Slots V} {w : V → ℕ}

structure Rebuild (B : Matrix V V K) (t : Finset V) (f : V → K)
    (p : V) (R : Finset V) (b : V → K) : Prop where
  source : f p = ∑ i ∈ R, b i * f i
  row : ∀ j ∈ t, B p j = ∑ i ∈ R, b i * B i j

def drift (p : V) (R : Finset V) (b y : V → K) := y p - ∑ i ∈ R, b i * y i

theorem Rebuild.residual (g : Rebuild B t f p R b)
    {z : Bool ⊕ V → K} (q : Supp (Halo t) z) :
    mv (probes B f y) z (inr p) =
      (∑ i ∈ R, b i * mv (probes B f y) z (inr i)) - drift p R b y * z (inl true) := by
  let A := probes B f y
  have step (j : Bool ⊕ V) :
      A (inr p) j * z j = (∑ i ∈ R, b i * (A (inr i) j * z j)) -
        (if j = inl true then drift p R b y * z (inl true) else 0) := by
    by_cases a : j ∈ Halo t
    · rcases j with (_|_)|j
      · simp only [A,probes,target,Bool.false_eq_true,if_false,g.source,neg_mul,sum_neg_distrib,
          sub_zero,Finset.sum_mul]
        simp [mul_assoc]
      · simp [A,probes,target,drift,sub_mul,Finset.sum_mul,mul_assoc]
        <;> ring
      · simp [A,probes,g.row j (inr_mem_disjSum.mp a),Finset.sum_mul,mul_assoc]
    · have n : j ≠ inl true := fun l => a (by simp [l,Halo])
      simp [q j a,n]
  change mv A z (inr p) = (∑ i ∈ R, b i * mv A z (inr i)) - _
  unfold mv
  simp_rw [step]
  rw [sum_sub_distrib,sum_comm]
  simp only [sum_ite_eq',mem_univ,if_true,Finset.mul_sum]

end Compress

end
end FastLDMI.TS2
