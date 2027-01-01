import FastLDMI.TS2.Recursive.Extraction

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Recursive

open Tier.Panel Numeric.Entry Numeric.Entry.Code
variable {i : ℕ} {K : Type} [Field K] {B G Q : PairTable i K}
    {A : ChartMat i K} {y : Face i K} {p q : Labels i}
    {T U : Type} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

open Reduction.Padding

def halves (i : ℕ) : Fin (2*i) ≃ Labels i :=
  (finCongr (show 2*i = i+i by omega)).trans finSumFinEquiv.symm

def seed (B : PairTable i K) : First.M i K :=
  fun a b => Reduction.Padding.attach B (Initial.relabel (halves i) a) (Initial.relabel (halves i) b)

theorem start (B : PairTable i K) : Extracts (seed B) B := by
  unfold seed
  apply rename _ (halves i)
  intro j z h k
  have p (v : Labels i) : z (inl v) = -LDMI.basis j v := by
    have r := congrFun h (inr v)
    rw [mv,Fintype.sum_sum_type] at r; simp [Reduction.Padding.attach,LDMI.basis] at r ⊢
    simpa using (neg_eq_iff_eq_neg.mp r)
  have r := congrFun h (inl k)
  rw [mv,Fintype.sum_sum_type] at r; simp [Reduction.Padding.attach,p,LDMI.basis] at r
  exact eq_of_sub_eq_zero (by rwa [sub_eq_neg_add])

theorem prepare {H : First.M i K} (z : Extracts H B) (h : 0 < rows i)
    (l : ℤ) (c : Fin i → ℤ) :
    Extracts (First.result h (H,l,c)).mat B := by
  apply rename (A:=(Sign.start (⟨0,h⟩ : Fin (rows i)) H l c).mat) _ (forSign ..)
  intro j u g k
  let m : Axes (Fin (2*i)) (Fin i) → Axes (First.Term (rows i) i) (Fin i) :=
    Sum.map inr id
  apply z j (u ∘ m) _ k
  funext v
  have p := congrFun g (m v)
  rcases v with t|t <;>
    simpa [mv,Fintype.sum_sum_type,m,Sign.start,Sign.route,LDMI.blocks,LDMI.basis]
      using p

end Recursive

end
end FastLDMI.TS2
