import WLMI.PivotBits.Bounds
import WLMI.Algebra.Inverse
import WLMI.Height.Tables

/-!
# Direct connection to the square and rectangular elimination programs
-/
noncomputable section
namespace WLMI.PivotBits
open Gauss Height
variable {K : Type} [Field K] [DecidableEq K] {m n r a t b L : ℕ}
    {g : Gauge K} {A : Mat K m n}

def ScalarSweeps (E : Engine K n t) : Prop := ∀ X, Sequential X (E.inv X)

private theorem sweep_transport {s : ℕ} (hd : m=n) (hc : s=t)
    {E : Engine K n t} {e : Engine K m s = Engine K n t} (h : ScalarSweeps E) :
    ScalarSweeps (e.mpr E) := by
  subst n t; exact h

theorem power_sweeps (P : Scheme K r L) (k : ℕ) (h : 2^k ≤ r) :
    ScalarSweeps (power P k h) := by
  induction k with
  | zero => exact Sequential.one
  | succ k ih =>
    have h₀ : 2^k ≤ r := by rw [pow_succ] at h; omega
    let f := fun t => level L*(k+1+1)*t*t
    have h₁ := pow_succ 2 k
    have h₂ := mul_two (2^k : ℕ)
    apply sweep_transport h₁ (congrArg f h₁)
    apply sweep_transport h₂ (congrArg f h₂)
    exact Sequential.four (ih h₀)
    · rw [h₂]
    · rw [h₁]

/-- Every output of the actual rectangular generalized-inverse routine.
The bound is uniform in the chosen multiplication scheme. -/
theorem eliminate_bound (P : Scheme K (2*r) L) (hr : 0 < r) (hm : m ≤ r) (hn : n ≤ r)
    (ha : Table g A b) :
    Table g ((eliminate P hr hm hn).inv A) (budget g (4*r) b) := by
  let s := 2 ^ Nat.clog 2 r
  have hs : s ≤ 2*r := MM.padded_side (by decide) hr
  have h₁ : Table g (Gauss.resize s s A) b := ha.resize s s
  have h₂ := Sequential.bound (power_sweeps P _ hs _) h₁
  obtain ⟨d,hd,hb,h⟩ := h₂.resize n m
  have he : budget g (s+s) b ≤ budget g (4*r) b := by
    have hm : s+s ≤ 4*r := by omega
    exact Nat.mul_le_mul hm (Nat.add_le_add_left hm _)
  exact ⟨d,hd,g.mono he hb,fun i j => g.mono he (h i j)⟩

end WLMI.PivotBits
