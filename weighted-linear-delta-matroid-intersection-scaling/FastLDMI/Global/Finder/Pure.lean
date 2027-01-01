import FastLDMI.Global.Finder.Rows

/-! # All pure rows are homogeneous at the lower end of the positive edge -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

namespace Shadow
open Heavy
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {k h p i j : V} {s : Slots V} {B : Matrix V V K} {f : V → K}
    {q r : V → ℤ} {l : ℤ} {n b γ L : ℕ} {v : Axis V}
    {E X A D T : Matrix V V K} {φ η : V → K} {t : V → ℤ}
    {u : Record V K} {m : Heavy.Machine V K}

def pureRows (k p : V) (u : Record V K) (f : V → K) :=
  Matrix.of fun i => if i = k then (f p)⁻¹ • Star.unitVec K p else u.vector i

theorem pure_apply (k p : V) (u : Record V K) (f : V → K) (x : V → K) :
    pureRows k p u f *ᵥ x = baseRow k p u f x := by
  funext i
  simp only [baseRow,mulVec,pureRows,of_apply]
  split
  · rw [smul_dotProduct,Star.unit_dot,smul_eq_mul,mul_comm,← div_eq_mul_inv]
  rfl

theorem support (x : Rows r q E X) (c : X *ᵥ exactRow q k φ = f)
    (n : f p ≠ 0) : r p = q k := by
  rw [← c,mulVec] at n
  obtain ⟨i,_,v⟩ := exists_ne_zero_of_sum_ne_zero n
  apply (x.same (left_ne_zero_of_mul v)).trans
  by_contra w
  exact (right_ne_zero_of_mul v) (if_neg (Ne.symm w))

structure Chosen (k p : V) (s : Slots V) (B : Matrix V V K) (f : V → K)
    (r q : V → ℤ) (E X : Matrix V V K) (φ : V → K) (u : Record V K) (t : V → ℤ) :
    Prop where
  graded : Rows r q E X
  physical : Ready q k φ
  fixed : X *ᵥ exactRow q k φ = f
  nonzero : f p ≠ 0
  result : Heavy.Exact k s B f r (q k) u t

namespace Chosen
variable (a : Chosen k p s B f r q E X φ u t)
include a

theorem pure (n : pureRows k p u f i j ≠ 0) : t i = r j := by
  rw [pureRows,of_apply] at n
  split at n
  · rename_i w
    subst i
    have y : j = p := by
      by_contra v
      exact n (by simp [Star.delta,v])
    rw [y,a.result.pivot,support a.graded a.fixed a.nonzero]
  exact (a.result.pure _ (by assumption) _ n).symm

theorem projection : Rows t r (pureRows k p u f) (pureRows k p u f) := by
  refine ⟨fun _ _ n => le_of_eq (congrArg Neg.neg (a.pure n)),?_⟩
  ext i j
  by_cases w : pureRows k p u f i j = 0
  · rw [lead_apply];simp [w]
  exact lead_eq (congrArg Neg.neg (a.pure w))

theorem projected : Rows t q (pureRows k p u f * E) (pureRows k p u f * X) :=
  a.graded.sequence a.projection

theorem read : pureRows k p u f *ᵥ f = Star.unitVec K k := by
  rw [pure_apply]
  funext i
  rw [baseRow,Star.delta]
  by_cases w : i = k
  · subst i; simp [a.nonzero]
  rw [if_neg w,if_neg (Ne.symm w)]
  exact (dotProduct_comm _ _).trans
    (a.result.orth i (a.result.covers_all ▸ mem_erase.mpr ⟨w,mem_univ _⟩))

end Chosen

end Shadow

end
end FastLDMI.Global.Finder
