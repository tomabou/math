import FastLDMI.Tier.Weak.Pass

/-! # Paid common-width descent with a reusable matrix action -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Weak
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}


open Pulse

def lower (alg : Algorithm V K) (v : Axis V) (x : Store V K)
    (mate : V → V) (owner : V → Option V) (g : V → V) (t : Finset V) (b : ℕ) := do
  let q ← ref x.q
  let l ← color v q t true
  let r ← color v q t false
  two alg v x mate owner g l r b

def allowance (n κ b : ℕ) := Gliding.Weak.charge n (2*κ+128) b

theorem duration {i : ℕ} (v : i ≤ n) :
    2+(4+i*40+1+(4+i*40+1+(Gliding.Weak.charge n κ b+1+
      (3+(Gliding.Weak.charge n κ b+1+15))))) ≤ allowance n κ b := by
  have p : (n+1)^2 ≤ (n+1)^2 * Numeric.Dispatch.root b :=
    Nat.le_mul_of_pos_right _ (Numeric.Dispatch.root_pos _)
  unfold allowance Gliding.Weak.charge
  linarith [Nat.zero_le (n^2)]

theorem lower_ok (svc : Gliding.Weak.Service n κ alg)
    (s : Schedule m δ P Y x L g t p b)
    (v : Axis V) (a : v.len ≤ n) (z : b ≤ n) :
    (lower alg v x P.mate Y.owner g t b).Ensures
      (Transport m δ P Y x L g t p b (allowance n κ b)) (allowance n κ b) := by
  refine Ensures.mono ?_ (duration a)
  unfold lower
  refine Pulse.local_read ?_
  refine Pulse.fixed (color_value v x.q t true) (color_time _ _ _ _) ?_
  refine Pulse.fixed (color_value v x.q t false) (color_time _ _ _ _) ?_
  refine (two_ok svc s a z).post ?_
  rintro o ⟨e,d,p,N,A,w,r,h⟩
  have k : Applies o.2 A (Gliding.Weak.charge n κ b+1+Gliding.Weak.charge n κ b) := h
  refine ⟨e,d,p,_,_,w,r,k.mono ?_⟩
  have := duration (b:=b) (κ:=κ) a; omega

end
end FastLDMI.Tier.Weak
