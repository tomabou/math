import FastLDMI.Tier.WeakPrice.Cut

/-! # Reading prices and two-sided price drift from the bottom -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}


def Bounded (p q : V → ℤ) (A : Matrix V V K) (l : ℤ) :=
  Respects p (fun i => q i + l) A

def EntryBound (p q : V → ℤ) (A : Matrix V V K) (i : V) (l : ℤ) :=
  ∀ j, A j i ≠ 0 → p j ≤ q i + l

def Dominates (z : Point V K) (q : V → ℤ) (A : Matrix V V K) (i : V) (l : ℤ) :=
  EntryBound z.q q (z.A * A⁻¹) i l

structure Drift (p : V → ℤ) (z : Point V K) (l : ℤ) : Prop where
  upper : Bounded z.q p z.A l
  lower : Bounded p z.q z.A⁻¹ l
  unit : IsUnit z.A.det

def Slack (q : V → ℤ) (X : Matrix V V K) (l : ℤ) :=
  ∀ ⦃i j⦄, X i j ≠ 0 → 0 ≤ q i + l + q j

variable {s d₁ : ℤ}

theorem bounded_mul (x : Bounded p q A s) (y : EntryBound q q₁ B i l) :
    EntryBound p q₁ (A*B) i (s+l) := by
  intro j n
  rw [Matrix.mul_apply] at n
  obtain ⟨k,_,v⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp v
  have z : p j ≤ q k + s := x a
  have u := y _ b
  omega

theorem current_price (z : Drift p u₀ s) (a : Dominates u₀ q A i l) :
    EntryBound p q A⁻¹ i (s+l) := by
  have h := bounded_mul z.lower a
  rwa [← Matrix.mul_assoc,nonsing_inv_mul _ z.unit,Matrix.one_mul] at h

theorem other_price (z : Drift p u₀ s) (v : Drift p u₁ s)
    (a : Dominates u₀ q A i l) : Dominates u₁ q A i (s+(s+l)) :=
  bounded_mul v.upper (current_price z a)

theorem Dominates.relax (v : Dominates u₀ q A i l) (e : l ≤ s) :
    Dominates u₀ q A i s := by
  intro j n
  exact (v _ n).trans (by omega)

theorem Dominates.row (v : Dominates u₀ q A i 0) (t : (A⁻¹ᵀ * u₀.Aᵀ) i j ≠ 0) :
    u₀.q j ≤ q i := by
  rw [←transpose_mul,transpose_apply] at t
  simpa using v _ t

theorem move_price (a : Bounded q q₁ B l)
    (w : ∀ j, B j i ≠ 0 → Dominates u₀ q A j s) :
    EntryBound u₀.q q₁ (u₀.A*A⁻¹*B) i (s+l) := by
  intro j n
  rw [Matrix.mul_apply] at n
  obtain ⟨k,_,v⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨r,t⟩ := mul_ne_zero_iff.mp v
  have z : q k ≤ q₁ i + l := a t
  have u := w _ t _ r
  omega

theorem slack_price (v : Slack p X l) (a : EntryBound p q A⁻¹ i s)
    (b : EntryBound p q A⁻¹ j d₁) (n : Table.inBasis A X i j ≠ 0) :
    0 ≤ q i + (l+s+d₁) + q j := by
  rw [Table.inBasis,Matrix.mul_apply] at n
  obtain ⟨k,_,t⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨w,r⟩ := mul_ne_zero_iff.mp t
  rw [Matrix.mul_apply] at w
  obtain ⟨h,_,u⟩ := exists_ne_zero_of_sum_ne_zero w
  obtain ⟨o,x⟩ := mul_ne_zero_iff.mp u
  have d := a _ (show A⁻¹ h i ≠ 0 from o)
  have e := b _ r
  have f := v x
  omega

theorem wp4 (s : ℤ) (u : Slack p X (2*s)) (c : Drift p u₀ s) (d : Drift p u₁ s)
    (a : Dominates u₀ q A i 0) (b : Dominates u₁ q A j 0) (w : Table.inBasis A X i j ≠ 0) :
    0 ≤ q i + 4*s + q j := by
  have h := slack_price u (current_price c a) (current_price d b) w
  omega

end
end FastLDMI.Tier.WeakPrice
