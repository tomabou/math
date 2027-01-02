import NR15.Flag.SummitGrowth

/-! Logarithms of all polynomially bounded dimensions are
uniform logarithms of the ambient length. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Summit
open NR53 NR15.Run NR15.Root
open scoped Classical
namespace Size
variable {f g u v : Fun} {a b : Size → ℕ}


theorem log_growth {C d p r k : ℕ} (h : k ≤ C * logFactor (p+r)^d * p) :
    logFactor k ≤ (C+2+d+2)*logFactor (p+r) := by
  let l := logFactor (p+r)
  have l₀ : 1 ≤ l := logFactor_pos _
  have lp : p < 2^(2*l) :=
    (lt_of_le_of_lt (show p ≤ p+r+2 by omega)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p+r+2))).trans_le
      (Nat.pow_le_pow_right (by decide) (show l+1 ≤ 2*l by omega))
  have c : C+2 < 2^((C+2)*l) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ l₀))
  have w : l^d ≤ 2^(d*l) := by
    rw [mul_comm d, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have z : k+2 ≤ (C+2)*l^d*2^(2*l) := by
    rw [add_mul,add_mul]
    exact Nat.add_le_add (h.trans (Nat.mul_le_mul_left _ lp.le))
      ((Nat.le_mul_of_pos_right _ (pow_pos l₀ d)).trans
        (Nat.le_mul_of_pos_right _ (by positivity)))
  have t : k+2 < 2^((C+2+d+2)*l) := by
    rw [add_mul,add_mul,pow_add,pow_add]
    exact z.trans_lt (Nat.mul_lt_mul_of_pos_right
      ((Nat.mul_lt_mul_of_pos_right c (pow_pos l₀ d)).trans_le
        (Nat.mul_le_mul_left _ w)) (by positivity))
  exact (Nat.log_lt_of_lt_pow (by omega) t).le

namespace Bud
theorem logs (h : Bud (fun x => (a x:ℝ)) P) :
    Bud (fun x => (logFactor (a x):ℝ)) (fun _ => 1) := by
  obtain ⟨C,d,w⟩ := h
  refine ⟨C+2+d+2,1,fun x => ⟨by positivity,?_⟩⟩
  rw [pow_one,mul_one,L]
  have g := (w x).2
  unfold L P at g
  dsimp only at g ⊢
  have t : a x ≤ C * logFactor (x.p+x.r)^d*x.p := by exact_mod_cast g
  exact_mod_cast log_growth t

theorem const (n : ℕ) : Bud (fun _ => (n:ℝ)) (fun _ => 1) :=
  ⟨n,0,fun x => ⟨by positivity,by simp⟩⟩
theorem one : Bud (fun _ => 1) (fun _ => 1) := of_le (fun _ => zero_le_one) (fun _ => le_rfl)
theorem num (n : ℕ) (a : ∀ x, 1 ≤ u x) : Bud (fun _ => (n:ℝ)) u := (const n).lift a
theorem sum (h : Bud (fun x => (a x:ℝ)) u) (k : Bud (fun x => (b x:ℝ)) u) :
    Bud (fun x => ((a x+b x:ℕ):ℝ)) u := (h.plus k).adapt fun _ => (Nat.cast_add ..).symm
theorem nscale (c : ℕ) (h : Bud (fun x => (a x:ℝ)) u) :
    Bud (fun x => ((c*a x:ℕ):ℝ)) u := ((const c).byL h).adapt fun _ => (Nat.cast_mul ..).symm
theorem product (h : Bud (fun x => (a x:ℝ)) u)
    (k : Bud (fun x => (b x:ℝ)) (fun _ => 1)) :
    Bud (fun x => ((a x*b x:ℕ):ℝ)) u := (h.withL k).adapt fun _ => (Nat.cast_mul ..).symm
theorem pow (h : Bud (fun x => (a x:ℝ)) (fun _ => 1)) (k : ℕ) :
    Bud (fun x => ((a x^k:ℕ):ℝ)) (fun _ => 1) := by
  induction k with
  | zero => simpa using one
  | succ k t => simpa only [pow_succ] using t.product h

end Bud
end Size
end NR15.Flag.Ordered.Bottom.Pass.Summit
