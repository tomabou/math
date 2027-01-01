import FastLDMI.Stash.Bank

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Stash
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing
variable {X Y Z : List (Trace V)} {e : Trace V}
open Ridge
variable {j₀ : Fin k} {c : Fin k → ℕ} {m₀ m₁ : ℕ}
open Small
open Motion Stability
variable {d : Motion.Decision V K} {α : ℤ} {μ : V → V}
variable [DecidableEq K] {G : Finset V}
variable {I : Finset V}


def surplus (M n : ℕ) (D C : Finset V) (x y : Store V K) (l : ℤ) : ℤ :=
  Meter.released M (M^2) n C x y l + reserve M D C y - reserve M D C x

def terms (M n a : ℕ) (D C : Finset V) (μ : V → V) (j : V) (x y : Store V K) (l : ℤ) :=
  surplus M n D C x y l + (share M a:ℤ)*splitFee μ j C x y l

local notation "out" => (Grove.clean C P.mate x d 1)
variable (z₀ : Scene P C x L) (w₀ : Hunt.Action x.m x.B x.q α f C d)
  (b₀ : Choice M a C x d G)
include z₀ w₀ b₀

theorem surplus_pos (D : Finset V) (m : 3*a ≤ 4*C.card) (b : C.card ≤ 2^n) :
    0 ≤ surplus M n D C x out 1 := by
  have k := pay_rest z₀ w₀ b₀ D (empty_subset G)
  rw [sum_empty,sum_empty] at k
  have g := outside z₀ w₀ b m b₀.1
  unfold surplus
  omega

theorem terms_pos (D : Finset V) (m : 3*a ≤ 4*C.card) (b : C.card ≤ 2^n)
    (r : j ∈ C) :
    0 ≤ terms M n a D C P.mate j x out 1 :=
  add_nonneg (surplus_pos z₀ w₀ b₀ _ m b)
    (mul_nonneg (Int.ofNat_nonneg _) (split_pos
      ((Meter.shift_clean z₀ w₀).mono (subset_univ C)) r _))

theorem can_pay (m : 3*a ≤ 4*C.card) (b : C.card ≤ 2^n) (r : j ∈ C) (s : j ∈ D) :
    Affords M a D C G x out (terms M n a D C P.mate j x out 1).toNat := by
  intro I l
  have f := missed z₀ w₀ b₀ r s l
  have g := outside z₀ w₀ b m b₀.1
  have u := pay_rest z₀ w₀ b₀ D l
  unfold terms surplus
  omega

omit z₀ w₀ b₀ [DecidableEq K] in
theorem surplus_add (M n : ℕ) (D C : Finset V) (x y z : Store V K) (l h : ℤ) :
    surplus M n D C x z (l+h) = surplus M n D C x y l + surplus M n D C y z h := by
  unfold surplus Meter.released
  rw [Meter.credit_add _ _ _ _ (Meter.top M C y)]
  omega

omit z₀ w₀ b₀ [DecidableEq K] in
theorem terms_add (M n a : ℕ) (D C : Finset V) (μ : V → V) (j : V)
    (x y z : Store V K) (l h : ℤ) :
    terms M n a D C μ j x z (l+h) = terms M n a D C μ j x y l + terms M n a D C μ j y z h := by
  unfold terms
  rw [surplus_add _ _ _ _ _ y,split_add _ _ _ _ y,mul_add]
  omega


end
end FastLDMI.Stash
