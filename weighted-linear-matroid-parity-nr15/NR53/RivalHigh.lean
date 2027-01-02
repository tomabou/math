import NR53.TierScale
import NR53.RivalRadius

/-! Convert the geometric part of O.3 to an integer scale without
rounding the observed radius up to the whole matrix. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Route
open Finset

section
variable {F : Type} [Field F] {r m N k L : ℕ} {x : Input F} {u : Answer}
  {δ : ℝ} {I : Type*}

def liftHigh (v R : ℕ) := max (v^16) (R*v^8)

theorem cover_high {v : ℕ} (p : 0 < r) (a : r ≤ v^12) (R : ℕ) :
    ∃ z : ℕ, cubefloor r ≤ z ∧ R ≤ 1*cubefloor r*z ∧
      z*r ≤ 24*liftHigh v R := by
  let d := cubefloor r
  let z := d+R/d+1
  have h : 0 < d := cubic_pos p
  have k := Nat.div_mul_le_self R d
  have f := Nat.mod_lt R h
  have j := Nat.mod_add_div R d
  rw [mul_comm d (R/d)] at j
  have w : R ≤ z*d := by simp only [z,add_mul,one_mul];omega
  have u : z*d ≤ 2*d^2+R := by
    have q : d ≤ d^2 := Nat.le_self_pow (by decide) _
    unfold z
    rw [add_mul,add_mul,one_mul,pow_two] at *
    omega
  have b : d ≤ v^4 := by
    have t := (cubic_le r).trans a
    rw [show v^12 = (v^4)^3 by ring] at t
    exact le_of_not_gt (fun e => t.not_gt (Nat.pow_lt_pow_left e (by decide)))
  have b₂ : d^2 ≤ v^8 := (Nat.pow_le_pow_left b 2).trans_eq (by ring)
  refine ⟨z,le_trans (Nat.le_add_right d (R/d)) (Nat.le_succ _),
    by rw [one_mul,mul_comm];exact w,?_⟩
  calc
    _ ≤ z*(8*d^3) := Nat.mul_le_mul_left z (cubic_bound p)
    _ = 8*(z*d)*d^2 := by ring
    _ ≤ 8*(2*v^8+R)*v^8 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (u.trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ b₂) _))) b₂
    _ = 16*v^16+8*(R*v^8) := by ring
    _ ≤ _ := by unfold liftHigh; omega

end

/-! Ledger bound for an unrestricted batched run in terms of its own
reflected endpoints. The stopping test still uses the original L. -/
section
variable {F : Type} [Field F] {r m N k L : ℕ} {x : Input F} {u : Answer}
  {δ : ℝ} {I : Type*} {f : Service F}
variable [DecidableEq F] {v R : ℕ}

theorem bill_high (h : 0 < δ) (w₀ : Valid (x,u)) (p : 0 < x.rows)
    (a : x.rows ≤ v^12) (b : spanSize x ≤ N) :
    billLoop (oneRate (2+δ)) (fast F) x u L ≤
      42000*((liftHigh v (reachBill (fast F) x u L):ℝ) * multiplier δ (v^12) N) := by
  obtain ⟨z,d,e,j⟩ := cover_high p a (reachBill (fast F) x u L)
  have l := fast_charge F h
  obtain ⟨q,t,w,g⟩ := l.pays w₀ p L
  have f := (fits_min (fast F) x u L _ _ w).limits (c := 1) p d e
  norm_num at f
  apply g.trans (mul_le_mul_of_nonneg_right f (zero_le_one.trans (l.one p)) |>.trans _)
  have r := quota h.le p a b
  have n : 0 ≤ multiplier δ (v^12) N := (Nat.cast_nonneg _).trans (multiplier_ge (p.trans_le a) h.le N)
  have s : (z:ℝ)*x.rows ≤ 24*(liftHigh v (reachBill (fast F) x u L):ℝ) := by exact_mod_cast j
  calc
    _ = 70*(z:ℝ)*(logFactor x.rows * oneRate (2+δ) x) := by ring
    _ ≤ 70*(z:ℝ)*(25*x.rows * multiplier δ (v^12) N) := by gcongr
    _ = 1750*((z:ℝ)*x.rows)*multiplier δ (v^12) N := by ring
    _ ≤ 1750*(24*(liftHigh v (reachBill (fast F) x u L):ℝ))*multiplier δ (v^12) N := by gcongr
    _ = _ := by ring

end

end NR53.Ordinary.Route
