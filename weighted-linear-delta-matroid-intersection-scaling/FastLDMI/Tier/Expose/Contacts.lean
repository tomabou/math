import FastLDMI.Tier.Expose.Drift

/-! # Accumulating contacts in fixed bottom coordinates -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Expose
open Polar Bundle Arbor Motion Port Sectional Traverse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


theorem whole (u : Aligned g X) : Sectional.diagonal g X = X := by
  ext i j
  by_cases h : g i = g j
  · exact diagonal_in h _
  rw [diagonal_out h]
  exact Eq.symm (by_contra fun n => h (u n))

theorem absent (u : Between g X) : Sectional.diagonal g X = 0 := by
  ext i j
  by_cases h : g i = g j
  · rw [diagonal_in h,u _ _ h];rfl
  exact diagonal_out h _

theorem both (u : Between g X) (h : Aligned g A) :
    Sectional.diagonal g (Aᵀ*X*A) = 0 := by
  rw [diagonal_right h,diagonal_left h.transpose,absent u,Matrix.mul_zero,Matrix.zero_mul]

theorem no_contact (u : Between g X) (h : Aligned g A) : Between g (Aᵀ*X*A) := by
  intro i j v
  rw [← diagonal_in v (Aᵀ*X*A),both u h];rfl

theorem combine (u : Between g X) (h : Aligned g A) (v : Aligned g B) :
    Sectional.diagonal g (Aᵀ*X*A+B) = B := by
  have w : Sectional.diagonal g (Aᵀ*X*A+B) =
      Sectional.diagonal g (Aᵀ*X*A) + Sectional.diagonal g B := by
    ext i j
    by_cases y : g i = g j
    · simp only [Matrix.add_apply,diagonal_in y]
    rw [diagonal_out y,Matrix.add_apply,diagonal_out y,diagonal_out y,add_zero]
  rw [w,both u h,whole v,zero_add]

theorem next_alt (u : Alt X) (a : Alt B) (A : Matrix V V K) :
    Alt (Aᵀ*X*A+B) := by
  refine Frontier.alt_sum ?_ a
  apply Star.alt_of_quad
  intro v
  rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,
    transpose_transpose,Star.alternating u]

theorem support_next (u : Aligned g X) (h : Aligned g A) (v : Aligned g B) :
    Aligned g (Aᵀ*X*A+B) := by
  intro i j n
  by_contra d
  have a : (Aᵀ*X*A) i j = 0 := by_contra fun z => d ((h.transpose.mul u |>.mul h) z)
  have b : B i j = 0 := by_contra fun z => d (v z)
  exact n (by rw [Matrix.add_apply,a,b,add_zero])

theorem next_between (u : Between g X) (h : Aligned g A) (v : Between k B) (m : Merges k g) :
    Between k (Aᵀ*X*A+B) := by
  intro i j d
  rw [Matrix.add_apply,v _ _ d,no_contact u h _ _ (m d),add_zero]

theorem next_slack (u : Respects (-x.q) x.q X) (d : Strength s q x A)
    (marg : WeakPrice.Slack q B (2*s)) (w : Traverse.Valid (policy s) x a b) :
    WeakPrice.Slack q (Aᵀ*X*A+B) (2*s) := by
  intro i j v
  by_cases p : B i j = 0
  · rw [Matrix.add_apply,p,add_zero] at v
    have r := (d.drift w x.m).upper
    have t := (r.transpose.mul u |>.mul r) v
    change -(q i + (s:ℤ)) ≤ q j + (s:ℤ) at t
    omega
  exact marg p
end
end FastLDMI.Tier.Expose
