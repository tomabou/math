import NR15.Tenure.Pulse

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tenure

open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {p d D i j k l s e a h R b u n : ℕ} {c : Mem ℕ}



theorem peak (p₀ : 0 < p)
    (g : D < d) (e : d ≤ latest p c d + D) (r : R ≤ p^d)
    (s₀ : 1 ≤ s) :
    R*R*R ≤ (p^D+1)*saved R s p d c := by
  let j := latest p c d
  have pj : 0 < j := by unfold j;omega
  have q : j-1 < d := by
    have l : j ≤ d := latest_le ..;omega
  have h : p^(j-1) ≤ pool d c := by
    exact (ran pj).trans (single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_range.mpr q))
  have z : R ≤ (p^D+1) * (p*pool d c) := by
    calc
      _ ≤ p^(j+D) := r.trans (Nat.pow_le_pow_right p₀ e)
      _ = p^D*(p*p^(j-1)) := by
        rw [← pow_succ',Nat.sub_add_cancel pj,pow_add,mul_comm]
      _ ≤ _ := Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_left _ h)
  rw [saved,mul_left_comm]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ s₀) z


end NR15.Tenure
