import NR15.Root.MdPopBound
import NR15.Root.MdPopClock
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo.Pop
open NR53 NR53.Branched NR53.Phys
open NR15.Stairs NR15.Root.Solo.Relaunch NR15.Run
open NR15.Flag.Lookahead NR15.Flag.Tail
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {δ : ℝ}
    {C : ℕ} {solver : NR53.Recovery.Book.Solver F}
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open NR15.Flag.StaticCost
variable {h : Pitch} {n p r i j B d k l e a T₀ : ℕ} {X J Y : Selection p}


def toll (h : Pitch) (k d : ℕ) := 64*(d+k*groups h)
def full (h : Pitch) (k d : ℕ) := toll h k d + k*extra h (k-1)

def ceiling (h : Pitch) (d : ℕ) :=
  128*(d+(h.d+1)*(2*(h.H*h.H)/h.a))
def totalCost (h : Pitch) (i d : ℕ) :=
  ceiling h d + 5*(h.d+1)*(2*(h.H*h.H)/h.a)*(h.depth i+1)

theorem extra_mono (v : h.Valid) : Monotone (extra h) := by
  apply monotone_nat_of_le_succ
  intro i
  have e : h.depth i + 1 ≤ h.depth (i+1) + 1 := by
    have q := v.next i
    unfold Pitch.depth
    omega
  exact Nat.mul_le_mul_left _ e

theorem toll_step (h : Pitch) (st : Stable X J Y)
    (sz : l ≤ 2*distance J Y + 2*groups h) (k : ℕ) :
    toll h k (distance X J) + 32*l ≤ toll h (k+1) (distance X Y) := by
  unfold toll
  rw [st.measured,Nat.succ_mul k (groups h)]
  omega

theorem full_step (v : h.Valid) (st : Stable X J Y)
    (sz : l ≤ 2*distance J Y + 2*groups h) (k : ℕ) :
    full h k (distance X J) + 32*l + extra h k ≤ full h (k+1) (distance X Y) := by
  have t := toll_step h st sz k
  have q := Nat.mul_le_mul_left k (extra_mono v (Nat.sub_le k 1))
  unfold full
  rw [Nat.add_sub_cancel,Nat.succ_mul k (extra h k)]
  omega

theorem groups_eq (h : Pitch) : groups h = 2*(h.H*h.H)/h.a := by rw [groups,mul_assoc]

theorem toll_limit (v : k ≤ h.d+1) (d : ℕ) :
    toll h k d ≤ ceiling h d := by
  have := Nat.mul_le_mul_right (groups h) v
  rw [ceiling,← groups_eq,toll]
  omega

theorem full_limit (v : k ≤ h.d) (d : ℕ) :
    full h (k+1) d ≤ totalCost h k d := by
  unfold full totalCost
  rw [Nat.add_sub_cancel,← groups_eq]
  refine Nat.add_le_add (toll_limit (by omega) _) ?_
  rw [extra]
  have := Nat.mul_le_mul_right (5*groups h*(h.depth k+1)) (show k+1 ≤ h.d+1 by omega)
  exact this.trans_eq (by ring)

theorem widths (size : ∀ i ≤ h.d, Conditions h i n p r B) (u : i ≤ k) (v : k ≤ h.d+1) :
    h.width i ≤ h.width k := by
  induction k, u using Nat.le_induction with
  | base => exact le_rfl
  | succ k t ih => exact (ih (by omega)).trans (size k (by omega)).up

theorem opening_mono (dt : 0 < δ) (v : h.width (i+1) ≤ h.width k)
    (b : j ≤ e) (u : a+32*l ≤ d) :
    price δ h i j B a l ≤ opening δ h.N h.H (h.width k) e B d :=
  mul_le_mul_of_nonneg_left (envelope_mono dt (Nat.add_le_add v b) le_rfl u) (by norm_num)

end NR15.Root.Cargo.Pop
