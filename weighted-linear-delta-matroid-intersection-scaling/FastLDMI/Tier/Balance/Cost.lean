import FastLDMI.Tier.Balance.Apply

/-! # Accounting for every recursion level at the paid threshold -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Balance
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice RestorePrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {R : Matrix V V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}

variable {s : ℕ} {α β : RestorePrice.Jobs V K} {ρ : RestorePrice.Move V}


variable {r₀ r₁ : Moment V} {c₀ c₁ : Cut V} {T : Agenda V} {H : Sequence ξ s T} 
variable {d₀ d₁ : Groups V}

variable {p₀ : V → Option (Cut V)} {u d₂ : V → V}


open Numeric.Dispatch

def coefficient (κ n : ℕ) := (32*κ+6000)*(depth n+1)

theorem charge_le (a : b ≤ m) : callFee n κ b ≤ callFee n κ m :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt a) 1)

private theorem root_cover (n m : ℕ) : (n+1)^2 ≤ (n+1)^2 * Numeric.Dispatch.root m :=
  Nat.le_mul_of_pos_right _ (root_pos _)

private theorem body_price (h : 10*s ≤ m) :
    bodyFee n κ s ≤ (32*κ+6000)*(n+1)^2*Numeric.Dispatch.root m := by
  have b := charge_le (κ:=κ) (n:=n) (b:=10*s) h
  have a := charge_le (κ:=κ) (n:=n) (show 4*s ≤ m by omega)
  have e := root_cover n m
  unfold bodyFee Target.levelFee contactFee Target.restoreFee Target.payFee Target.settleFee Target.moveFee
  unfold callFee Gliding.Weak.charge at a b ⊢
  linarith [Nat.zero_le n,Nat.zero_le (n^2)]

private theorem initial_price (h : 10*s ≤ m) :
    100+160*n+baseFee n κ s+100*(n+1)^2 ≤ (32*κ+6000)*(n+1)^2*Numeric.Dispatch.root m := by
  have a := charge_le (κ:=κ) (n:=n) (show s ≤ m by omega)
  have e := root_cover n m
  unfold baseFee Target.restoreFee Target.payFee Target.settleFee Target.moveFee
  have y := Nat.zero_le (callFee n κ s)
  unfold callFee Gliding.Weak.charge at a y ⊢
  linarith [Nat.zero_le n,Nat.zero_le (n^2)]

theorem fee_bound (h : 10*s ≤ m) : fee n κ s ≤ coefficient κ n * (n+1)^2 * Numeric.Dispatch.root m := by
  have a := Nat.mul_le_mul_left (depth n) (body_price (n:=n) (κ:=κ) h)
  have r := initial_price (n:=n) (κ:=κ) h
  unfold fee coefficient solveFee;linarith

theorem reserve (a : b ≤ n) (h : 100*(depth n+1) ≤ m) :
    (s:ℤ)+debit (depth b) s ≤ ↑(m*s : ℕ) - s := by
  have t := depth_mono a
  have e : (68:ℤ)*(depth b)+8 ≤ m := by omega
  have x := mul_le_mul_of_nonneg_right e (show (0:ℤ) ≤ s by omega)
  unfold debit; push_cast;linarith
end
end FastLDMI.Tier.Balance
