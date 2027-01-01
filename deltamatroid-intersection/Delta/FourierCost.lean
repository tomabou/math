module

public import Delta.Unscale

/-! Explicit solution of the product recurrence. The factor 243 bounds
the total padded area divided by the original length. -/
@[expose] public section

namespace Delta
namespace Fourier
noncomputable section

variable {b c d ρ s t a m n p : ℕ} {r : Rate}

def allowance (s n R : ℕ) := 2000000*(s+1)^23*n*R

theorem stages_le (hp : 0 < b) (he : n = m*ρ) (ht : ρ^t = n) (hd : d ≤ n*n)
    (hn : 0 < n) (hr : 0 < p) :
    stages b c ρ m t + ((ρ^t + ρ^t*(m*(b*b*2))) + (d+d)*(b*b*3)) ≤
      n*c + (40*(t+1))*(n*n)*(p*b*b) := by
  have hm : m ≤ n := by
    rw [he]
    have h : 0 < m*ρ := he ▸ hn
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left h)
  have h₁ := Nat.le_mul_of_pos_left (n*n*(b*b)) hr
  have h₂ := Nat.le_mul_of_pos_right n hn
  have h₃ := Nat.le_mul_of_pos_right (n*n) (Nat.mul_pos hp hp)
  have h₄ := Nat.mul_le_mul_left n (Nat.mul_le_mul_right (b*b) hm)
  have h₅ := Nat.mul_le_mul_right (b*b) hd
  have h₆ := Nat.mul_le_mul_left t h₁
  unfold stages fftCost
  rw [ht,← he]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,Nat.zero_le (n*n*(b*b)),Nat.zero_le (t*(n*n*(b*b)))]

private theorem growth {u v : ℕ} (h : 4*u ≤ 3*v) : 486*u^23 ≤ v^23 := by
  have hh := Nat.pow_le_pow_left h 23
  rw [mul_pow,mul_pow] at hh
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3^23)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by decide : 3^23*486 ≤ 4^23)).trans hh

theorem allowance_step (h : 4*(t+1) ≤ 3*(s+1)) (hn : n*n ≤ 243*d) (R : ℕ) :
    n*allowance t n R + (40*(t+1))*(n*n)*R ≤ allowance s d R := by
  have hu : 40*(t+1) ≤ 2000000*(t+1)^23 :=
    Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _)
  have hv := Nat.mul_le_mul_right (n*n) hu
  have h₁ := Nat.mul_le_mul_left (2000000*(t+1)^23) hn
  have h₂ := Nat.mul_le_mul_right (2000000*d) (growth h)
  unfold allowance
  rw [← mul_assoc n,← Nat.add_mul]
  exact Nat.mul_le_mul_right R (by linarith only [hv,h₁,h₂])

theorem padded_area (h : Radix ρ) (s : ℕ) :
    let t := (s+1)/2 + 2
    (ρ^t)*(ρ^t) ≤ 243*ρ^s := by
  intro t
  calc
    _ = ρ^(t+t) := (pow_add _ _ _).symm
    _ ≤ ρ^(5+s) := Nat.pow_le_pow_right h.pos (by unfold t; omega)
    _ = ρ^5 * ρ^s := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h.bounds.2 5)

theorem small_area (hr : Radix ρ) (hs : s < 12) (R : ℕ) :
    8*ρ^s*ρ^s*R ≤ allowance s (ρ^s) R := by
  have h : ρ^s ≤ 3^11 := (Nat.pow_le_pow_left hr.bounds.2 _).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have g : 8*ρ^s ≤ 2000000 := by omega
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (g.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))))

variable {W F : Type*} [Field F]

theorem product_pow (hr : Radix ρ) (hn : (ρ : F) ≠ 0) (hp : 0 < b) (hl : b ≤ r.limit)
    (s : ℕ) : MulAt W F r b (ρ^s) (allowance s (ρ^s) (r.price*b*b)) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases hs : s < 12
    · intro hi hj hk ha hb ba bb
      exact (base hp hl (Nat.pow_pos hr.pos) hi hj hk ha hb ba bb).weaken (small_area hr hs _)
    let u := (s+1)/2
    let t := u+2
    let a := ρ^u
    let m := ρ^(u+1)
    let n := ρ^t
    have hm : 0 < m := Nat.pow_pos hr.pos
    have ht : ρ^t = m*ρ := pow_succ _ _
    have he : (↑(ρ^t : ℕ) : F) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ hn
    have hd : ρ^s ≤ a*a := by
      unfold a
      rw [← pow_add]
      exact Nat.pow_le_pow_right hr.pos (by unfold u; omega)
    have h₁ : a+a ≤ m := by
      rw [← mul_two]
      exact (Nat.mul_le_mul_left a hr.bounds.1).trans (pow_succ ρ u).symm.le
    have h₂ : a ≤ n := Nat.pow_le_pow_right hr.pos (by unfold t; omega)
    have h₃ : t < s := by unfold t u; omega
    have h₄ : 4*(t+1) ≤ 3*(s+1) := by unfold t u; omega
    have h₅ := hd.trans (Nat.mul_le_mul h₂ h₂)
    intro hi hj hk ha hb ba bb
    refine (combine hr hm ht he (Nat.pow_pos hr.pos) hd (Nat.pow_pos hr.pos) h₁ (ih _ h₃)
      hi hj hk ha hb ba bb).weaken ?_
    exact (stages_le hp ht rfl h₅ (Nat.pow_pos hr.pos) r.pos).trans
      (allowance_step h₄ (padded_area hr s) _)

end
end Fourier
end Delta
