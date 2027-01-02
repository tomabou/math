import NR15.Flag.RatesRoot
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
noncomputable section
namespace NR15.Flag.StaticCost
open NR53 NR53.Repair.Actual.Middle.Veil
open Pinnacle.Express
open Pinnacle.Express.Ledger (L gain rich rich2 logarithm gain_one gain_lower)
open NR15 NR15.Root
open NR53.Wedge.Spin.Deferred.Nested
variable {δ : ℝ} {n d p N H M a b t T k Q j J m r q C R B : ℕ}

def reopen (H a d : ℕ) := quot H (4*a+14) (32*d)

theorem sufficient_reopen (v : 1 ≤ H) :
    (4*a+14)*(32*d) ≤ H*reopen H a d := quota v

namespace Shape
variable (s : Shape N H M)
include s

theorem envelope_track (dt : 0 < δ) (u : 4*a+14 ≤ B)
    (w : k ≤ reopen H a d + 4*(H*M)) (p : Q ≤ reopen H a d) :
    cap δ N H M k Q ≤ envelope δ N H M B d := by
  have y : H*reopen H a d ≤ 32*(B*d)+H := by
    refine ceiling.trans (Nat.add_le_add_right ?_ _)
    exact (Nat.mul_le_mul_right _ u).trans_eq (by ring)
  have v : H*(k+Q) ≤ 64*(B*d) + 6*(H*H*M) := by
    have a := (Nat.le_mul_of_pos_right H s.large).trans
      (Nat.le_mul_of_pos_right _ s.radius)
    have b := Nat.mul_le_mul_left H w
    rw [Nat.mul_add,show H*(4*(H*M))=4*(H*H*M) by ring] at b
    have c := Nat.mul_le_mul_left H p
    rw [Nat.mul_add]
    omega
  have g : (H:ℝ)*((k:ℝ)+Q) ≤ 64*((B:ℝ)*d) + 6*((H:ℝ)*H*M) := by exact_mod_cast v
  have e := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) N)
  have l : ((N:ℝ)*H*H*M + (N:ℝ)*H*((k:ℝ)+Q)) ≤
      64*((N:ℝ)*H^2*M+(N:ℝ)*B*d) := by
    linarith only [e,show (0:ℝ) ≤ (N:ℝ)*H^2*M by positivity]
  apply affine_ground dt (c:=6400000000000) _ (by norm_num)
  have q : 0 ≤ L N^3 * gain δ H := by unfold L gain;positivity
  have v₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l q)
    (show (0:ℝ) ≤ 100000000000 by norm_num)
  unfold ground
  convert v₁ using 1
  · unfold cap L gain; ring
  ring

theorem envelope_split (dt : 0 < δ) (u : 4*a+14 ≤ B) (w : 4*a+14 ≤ H)
    (p : k ≤ d+4*(H*M)) :
    Thin.Ready.Price δ N H a M k ≤ envelope δ N H M B d := by
  let z := reopen H a d + 4*(H*M)
  have v : (4*a+14)*k ≤ H*z := by
    have a₀ : (4*a+14)*d ≤ H*reopen H a d :=
      (Nat.mul_le_mul_left _ (by omega : d ≤ 32*d)).trans (sufficient_reopen s.large)
    unfold z
    refine (Nat.mul_le_mul_left _ p).trans ?_
    rw [Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add a₀ (Nat.mul_le_mul_right _ w)
  exact (allot (s.thin_packet (Q:=0) dt v) (by norm_num)).trans
    (s.envelope_track dt u le_rfl (Nat.zero_le _))

theorem envelope_idle (dt : 0 < δ) :
    Tilt.idleFee δ N H M ≤ envelope δ N H M B d := by
  have z := s.bounds dt (k:=0) (Q:=0)
  have c := s.envelope_base (B:=B) (k:=d) dt
  exact max_le (z.slice.trans c) (max_le (z.press.trans c) (s.envelope_tilt dt))

end Shape

end NR15.Flag.StaticCost

