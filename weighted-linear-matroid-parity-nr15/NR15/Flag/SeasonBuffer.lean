import NR15.Flag.SeasonTax
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
open NR15.Flag.Aux.Ridge
variable {ok : NR15.Root.TF.Sound F J} {pos : 0 < δ}
variable {u : Archive ok pos c p d}
namespace Parameters
def amount (p : Size) (a : Change d e) :=
  total p * rank p + total p * radius p * #a.flips + a.waste p
def base (p : Size) := total p * rank p * radius p
def B (p : Size) := 2*logFactor (total p)+1

theorem aw (p : Size) (a : Change d e) : allowance p a = (33*B p)*amount p a := rfl
theorem small_amount (p : Size) (a : Change d e) : total p*rank p ≤ amount p a :=
  by unfold amount;omega

variable (v : Sized c p)
include v
theorem small_base : total p * rank p ≤ base p :=
  Nat.le_mul_of_pos_right _ v.threshold_pos

theorem support (n : ℕ) (h : total p * rank p ≤ n) : service p ≤ 25*B p*n := by
  have z : 1 ≤ total p * rank p := Nat.mul_pos v.pos v.positive
  have t : total p * rank p ≤ B p*n := h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have f : B p * (total p * rank p) ≤ B p*n := Nat.mul_le_mul_left _ h
  change 21*total p * rank p+1 + B p*(3*total p*rank p) ≤ _
  linarith only [t,z,f]

theorem stash : capital c p ≤ 6*B p*spread c p*base p := by
  have h : reach c p ≤ spread c p * radius p :=
    le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 18)) (enough v)
  unfold capital
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h)).trans
  unfold B base; exact le_of_eq (by ring)

theorem capacity : service p + 2*capital c p ≤ buffer c p*base p := by
  have b := support v _ (small_base v)
  change _ ≤ 200*B p*(spread c p+1)*_
  linarith only [b,stash v,Nat.zero_le (B p*base p),Nat.zero_le (B p*spread c p*base p)]

theorem next_budget (a : Change d e) : 3*service p + 2*allowance p a ≤ buffer c p*amount p a := by
  have b := support v _ (small_amount p a)
  rw [aw]
  change _ ≤ 200*B p*(spread c p+1)*_
  linarith only [b,Nat.zero_le (B p*amount p a),Nat.zero_le (B p*spread c p*amount p a)]

omit v in
theorem positive (v : Sized c p) : 1 ≤ expense c p :=
  Nat.one_le_cast.mpr (Nat.mul_pos (by unfold maintenance;positivity) (Nat.mul_pos v.pos v.positive))

end Parameters
end NR15.Flag.Aux.Epoch
