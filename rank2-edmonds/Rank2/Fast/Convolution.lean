import Rank2.Fast.Resize

/-! Quasilinear multiplication over any field supplied with sufficiently
many distinct nodes. All numerical constants depend only on the slack. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}

theorem radix (hε : 0 < ε) : ∃ k : ℕ, 2 ≤ k ∧ ((2*k : ℕ):ℝ) < (k:ℝ)^(1+ε) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2+(2:ℝ)^ε⁻¹)
  have h₀ : (0:ℝ) < 2^ε⁻¹ := by positivity
  have hh : 2 < (k:ℝ) := by linarith
  have hb : 2 < (k:ℝ)^ε :=
    (Real.rpow_inv_lt_iff_of_pos (by norm_num) (by positivity) hε).mp (by linarith)
  refine ⟨k,by exact_mod_cast hh.le,?_⟩
  push_cast
  rw [Real.rpow_add (by linarith),Real.rpow_one,mul_comm]
  exact mul_lt_mul_of_pos_left hb (by linarith)

theorem height_power (k A t : ℕ) (hk : 2 ≤ k) : A^t ≤ (k^t)^A := by
  rw [← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hk _)) _

theorem extra_bits (k G : ℕ) (hk : 2 ≤ k) :
    ∃ P : ℕ[X], ∀ n t b h : ℕ, k^t ≤ k*n →
      4*(stageC k^2)^t*(keyH k G b+h) ≤ P.eval (b+n+h) := by
  let A := stageC k^2
  obtain ⟨H,hH⟩ := key_poly k G (Poly.basic (L := id) (n := id) fun _ : ℕ => le_rfl)
  refine ⟨C 4*(C k*X)^A*(H+X),fun n t b h hn => ?_⟩
  have hx : keyH k G b ≤ H.eval (b+n+h) := (hH b).trans (eval_mono H (by exact Nat.le_add_right b n |>.trans (Nat.le_add_right ..)))
  have hy : A^t ≤ (k*(b+n+h))^A :=
    (height_power _ _ _ hk).trans (Nat.pow_le_pow_left
      (hn.trans (Nat.mul_le_mul_left _ (by omega))) _)
  simp only [eval_mul,eval_pow,eval_C,eval_X,eval_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hy) (Nat.add_le_add hx (by omega))

theorem multiply (hε : 0 < ε) : MulSpeed ε := by
  obtain ⟨k,hk,he⟩ := radix hε
  obtain ⟨q,w,G,hq⟩ := get_inv k hk
  obtain ⟨P,hP⟩ := extra_bits k G hk
  obtain ⟨D,hD,ht⟩ := MM.absorb (costC k) (Nat.cast_nonneg _) he
  let U : ℝ := keyW k w + 16*(k:ℝ) + D*(k:ℝ)^(1+ε)
  refine ⟨2*k,U,P,by unfold U; positivity,?_⟩
  intro d n hd hn
  let t := Nat.log k n + 1
  have hlow : n ≤ k^t := (Nat.lt_pow_succ_log_self (by omega : 1 < k) _).le
  have hhi : k^t ≤ k*n := by
    rw [show t = Nat.log k n + 1 from rfl,pow_succ']
    exact Nat.mul_le_mul_left k (Nat.pow_log_le_self k hn.ne')
  obtain ⟨p,hp⟩ := power k t hk
  have hu : 1 ≤ 4*(stageC k^2)^t :=
    (one_le_pow₀ (one_le_pow₀ (stageC_pos k))).trans (Nat.le_mul_of_pos_left _ (by decide))
  refine ⟨_,_,extend_ok hq hd hlow hp hu (fun b h => hP n t b h hhi),?_⟩
  have hcost : ((costC k*(t+1)*(2*k)^t:ℕ):ℝ) ≤ D*(k:ℝ)^(1+ε)*(n:ℝ)^(1+ε) := by
    calc
      _ ≤ D*((k:ℝ)^(1+ε))^t := by
        simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow] using ht t
      _ = D*((k:ℝ)^t)^(1+ε) := by
        rw [← Real.rpow_mul_natCast (by positivity),
          ← Real.rpow_natCast_mul (by positivity),mul_comm (1+ε)]
      _ ≤ D*((k:ℝ)*n)^(1+ε) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hhi) (by linarith)) hD.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity),mul_assoc]
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (n:ℝ) ≤ (n:ℝ)^(1+ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le h₁ (by linarith : (1:ℝ) ≤ 1+ε)
  have h₃ : ((k^t:ℕ):ℝ) ≤ k*(n:ℝ)^(1+ε) :=
    (show ((k^t:ℕ):ℝ) ≤ k*(n:ℝ) by exact_mod_cast hhi).trans
      (mul_le_mul_of_nonneg_left h₂ (by positivity))
  unfold U
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,add_mul]
  exact add_le_add (add_le_add (le_mul_of_one_le_right (by positivity) (h₁.trans h₂))
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₃ (by norm_num))) hcost

end Rank2.Fast

