import Rank2.Forest.Allowance

/-!
# Linear charging by displacement size
We may use the worst quarter-power bound over all strip sizes. The
expensive full merge retains its separate term for the old conditions.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Secant Micro

def overhead := 1000000000000 * (Internal.cap Micro.evaluate + 1)

theorem overhead_low : 1000000000000 ≤ overhead :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem overhead_reads (w : ℕ) :
    facingW w 2 + detectW w 1 + 32*pairW w ≤ overhead*(w+1) := by
  unfold facingW attemptW trialW readW Code.matCost detectW checkW pairW overhead
  generalize Internal.cap Micro.evaluate = v
  nlinarith

namespace Allowance

variable {a : Allowance} {r : ℕ} {ε D : ℝ}

structure Cheap (a : Allowance) (r : ℕ) (ε D : ℝ) : Prop where
  okay : Enough a
  length : a.U + 1 ≤ a.M
  old : a.read + 2 ≤ a.M
  depth : a.fuel + 1 ≤ r
  weight : boost ε D a.U a.size ≤ r

def clock (r M : ℕ) := 128*overhead*(M*r)
def sweep (r M w s : ℕ) := 128*overhead*(M*(w+2+width s*r))

theorem Cheap.limit_le (ha : Cheap a r ε D) :
    a.limit ≤ 22*(a.read+2+width a.size*r) := by
  have hx : a.extra ≤ 22*width a.size := by unfold extra entryW width; omega
  have he := Nat.mul_le_mul (show a.fuel ≤ r by have := ha.depth; omega) hx
  unfold limit
  nlinarith only [he,Nat.zero_le (a.read+2)]

theorem Cheap.slot_le (ha : Cheap a r ε D) :
    a.slots ε D + facingW a.limit 2 + detectW a.limit 1 + a.limit ≤
      32*overhead*(a.read+2+width a.size*r) := by
  have hr : 0 < r := by have := ha.depth; omega
  have hi := Nat.le_mul_of_pos_right (width a.size) hr
  have hj := Nat.mul_le_mul_left (width a.size) ha.weight
  have hk := overhead_reads a.limit
  have hL : a.limit + 1 ≤ 23*(a.read+2+width a.size*r) := by
    have := ha.limit_le
    omega
  have hb := Nat.mul_le_mul_left overhead hL
  have hc := Nat.mul_le_mul_right (a.read+2+width a.size*r) overhead_low
  have he : overhead*(23*(a.read+2+width a.size*r)) =
      23*(overhead*(a.read+2+width a.size*r)) := by ring
  rw [he] at hb
  unfold slots
  rw [Nat.mul_assoc 32]
  omega

theorem Cheap.full_le (ha : Cheap a r ε D) :
    a.full ε D ≤ sweep r a.M a.read a.size := by
  have h := ha.slot_le
  have h' : a.slots ε D ≤ 128*overhead*(a.read+2+width a.size*r) :=
    le_trans (by omega : a.slots ε D ≤ 32*overhead*(a.read+2+width a.size*r))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))
  exact (Nat.mul_le_mul ha.length h').trans_eq (Nat.mul_left_comm ..)

theorem Cheap.rate_le (ha : Cheap a r ε D) :
    a.rate ε D ≤ clock r a.M := by
  have hr : 0 < r := by have := ha.depth; omega
  have hM : 0 < a.M := by have := ha.old; omega
  have hm := Nat.le_mul_of_pos_right a.M hr
  have hs : width a.size ≤ a.M := by have := ha.okay.narrow; omega
  have he : a.read+2+width a.size*r ≤ 2*(a.M*r) := by
    have := Nat.mul_le_mul_right r hs
    have := ha.old
    omega
  have ht := ha.slot_le.trans (Nat.mul_le_mul_left _ he)
  rw [show 32*overhead*(2*(a.M*r)) = 64*(overhead*(a.M*r)) from
      by generalize overhead = F; ring] at ht
  have hv := Nat.mul_le_mul_right (a.M*r) overhead_low
  have hu := Nat.mul_le_mul_left a.M ha.weight
  unfold rate clock localRate
  rw [Nat.mul_assoc 128]
  generalize overhead = F at ht hv ⊢
  omega

theorem Cheap.read_le (ha : Cheap a r ε D) :
    (a.U+1)*a.limit ≤ sweep r a.M a.read a.size := by
  have hs : a.limit ≤ 128*overhead*(a.read+2+width a.size*r) :=
    ha.limit_le.trans (Nat.mul_le_mul_right _ (by have := overhead_low; omega))
  exact (Nat.mul_le_mul ha.length hs).trans_eq (Nat.mul_left_comm ..)

theorem uniform {M k : ℕ} (hε : 0 < ε) (hD : 0 < D)
    (ha : Enough a) (hm : a.M = M)
    (hu : a.U+1 ≤ M) (hw : a.read+2 ≤ M) (hk : a.fuel ≤ k) :
    Cheap a (k+1+boost ε D M M) ε D := by
  subst M
  refine ⟨ha,hu,hw,by omega,?_⟩
  have hs : a.size ≤ a.M := by have := ha.narrow; unfold width at *; omega
  refine (boost_mono hε hD hs).trans (le_trans ?_ (Nat.le_add_left ..))
  unfold boost
  have ht : width a.U ≤ width a.M := by unfold width; omega
  gcongr

end Allowance
end Rank2.Forest.Circuit
