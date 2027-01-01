import FastLDMI.TS2.Recursive.Only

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

variable {M : Mat (Axes T (Fin i)) K}
def Emits (M : Mat (Axes T (Fin i)) K) (B : PairTable i K) :=
  ∀ x, (∀ t, mv M x (inl t) = 0) → ∀ k, mv M x (inr k) = mv B (x ∘ inr) k

theorem send (u : Packed T (Fin i) → K) (x : Axes T (Fin i)) :
    mv (orient M univ) u (inl x) =
      mv M (u ∘ inl) x + (Sum.elim (fun _ => 0) (u ∘ inr) x) := by
  have a (z : Axes T (Fin i)) :
      locate univ (inl z) = inl (inl z) := by rcases z with _|(_|_) <;> simp [locate]
  have b (z : Labels i) : locate (T:=T) univ (inr z) = inl (inr (inr z)) := by
    cases z <;> simp [locate]
  rw [mv,Fintype.sum_sum_type]
  simp only [orient,a,b,LDMI.blocks,Reduction.Padding.attach]
  cases x <;> simp [mv]

theorem receive (u : Packed T (Fin i) → K) (j : Labels i) :
    mv (orient M univ) u (inr j) = -u (inl (inr j)) := by
  have a (z : Axes T (Fin i)) :
      locate univ (inl z) = inl (inl z) := by rcases z with _|(_|_) <;> simp [locate]
  have b (z : Labels i) : locate (T:=T) univ (inr z) = inl (inr (inr z)) := by
    cases z <;> simp [locate]
  rw [mv,Fintype.sum_sum_type]
  simp [orient,a,b,LDMI.blocks,Reduction.Padding.attach]

theorem connection (e : Emits M B) : Extracts (orient M univ) B := by
  intro j u v k
  have h (t : T) : mv M (u ∘ inl) (inl t) = 0 := by
    simpa [send,LDMI.basis] using congrFun v (inl (inl t))
  have q : (u ∘ inl) ∘ inr = -LDMI.basis j := by
    ext p
    have w := congrFun v (inr p)
    rw [receive] at w
    simpa [LDMI.basis] using neg_eq_iff_eq_neg.mp w
  have d := congrFun v (inl (inr k))
  rw [send,e _ h,q] at d
  have b : mv B (-LDMI.basis j) k = -B k j := by simp [mv,LDMI.basis]
  rw [b] at d
  exact eq_of_sub_eq_zero (by rw [sub_eq_neg_add];exact d)

end Recursive

end
end FastLDMI.TS2
