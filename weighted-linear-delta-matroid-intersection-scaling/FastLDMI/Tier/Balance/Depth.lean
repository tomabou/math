import FastLDMI.Tier.Balance.Shape

/-! # Twice the bit count bounds every recursive branch -/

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


def Small (g k : V → V) (f : ℕ) :=
  ∀ i, 1 < mass g k (k i) → mass g k (k i) * 2^f < 3^f

def depth (n : ℕ) := 2*Scaling.bits n

theorem bit_threshold (n : ℕ) : n*2^depth n < 3^depth n := by
  unfold depth
  rw [pow_mul,pow_mul]
  have h := Nat.mul_lt_mul_of_pos_right (Scaling.bits_cover n)
    (by positivity : 0 < (2^2)^Scaling.bits n)
  rw [←mul_pow] at h
  exact h.trans_le (Nat.pow_le_pow_left (by decide : 2*(2^2) ≤ 3^2) _)

theorem first_small (a : Fintype.card V ≤ n) (g k : V → V) : Small g k (depth n) :=
  fun i _ => (Nat.mul_le_mul_right _ ((card_le_univ _).trans a)).trans_lt (bit_threshold _)

theorem next_small (z : SplitAt H d₀ p₀ u d₂) (a : Small ξ.low.m d₀.key (n+1)) :
    Small ξ.low.m (child p₀ u d₂ d₀).key n := by
  intro i y
  have b := lt_of_lt_of_le y (card_le_card (z.sub i))
  have h := a i b
  rw [pow_succ,pow_succ] at h
  have r := Nat.mul_le_mul_right (2^n) (z.reduced b)
  linarith

theorem last_small (z : Correct H d₀) (a : Small ξ.low.m d₀.key 0) : Merges d₀.key ξ.low.m := by
  intro i j y
  apply mass_low z _ y
  by_contra u
  have r := a i (by omega)
  simp at r
  omega
end
end FastLDMI.Tier.Balance
