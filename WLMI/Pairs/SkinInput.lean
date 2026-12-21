import WLMI.Pairs.SkinStart
import WLMI.Extension.OrbitCode
import WLMI.Transfer.ScalarChange
import WLMI.Trials.Algorithm
import WLMI.Recursion.SkinTools

/-! # Certificates over a field extension and the cost of embedding the input -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Final
open Function LV Model Model.Build WLMI.Flag Gauss
variable {K : Type} [Field K] [DecidableEq K] {n r R l a t u b v J : ℕ}

open Scalar
variable {L : Type} [Field L] (g : K →+* L)

theorem mapped (D F : Tab K r n) :
    Border.frame (convert g D) (convert g F) = (Border.frame D F).map g := by
  ext i j
  obtain ⟨j,d⟩ := j
  cases i <;> cases j <;> simp [Border.frame,convert,apply_ite g]

theorem origin (A : Part K n r) (f : Tuple (Slice n r)) :
    law (A.map g) f ↔ law A f := by
  have he : g (num A f) = num (A.map g) f := g.map_det (cols A f)
  rw [law,law,← he,ne_eq,ne_eq,← g.injective.eq_iff (a:=num A f) (b:=0),map_zero]

theorem back {v : WLMI.Input K r n} {y : SignedPrice n} (h : Claim (convertInput g v) y) :
    Claim v y := by
  unfold Claim convertInput at h
  simp only [mapped] at h
  exact ⟨(origin g _ _).mp h.live,h.price,fun i e he => h.dom i e ((origin g _ _).mpr he)⟩

theorem coord {v : Tab K r n} {f : Fin r → Fin n} (h : Reduce.Coordinates v f) :
    Reduce.Coordinates (convert g v) f := by
  intro i j; simp [convert,h i j,apply_ite g]

end WLMI.Skin.Final
end

/-! # Maximum cost of a simulated candidate and its decoding -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Final
open Function LV Model Model.Build WLMI.Flag Gauss
variable {K : Type} [Field K] [DecidableEq K] {n r R l a t u b v J : ℕ}

open Scalar Border

def quota (r n l u t : ℕ) :=
  10000*(Dummy.size r n+1)*(r+1)*((u+1)+(l+1)^2)+pace u*t

theorem decode_claim (hr : 0 < r) {v : Border.Full K r n} {y : SignedPrice (Dummy.size r n)}
    (h : Claim v y) : Given v (decode (Border.first hr n) r y) :=
  ⟨_,rfl,Border.offer h (Border.lists h.live (Border.first hr n))⟩

theorem enoughTime (r n l u t : ℕ) : t ≤ quota r n l u t :=
  le_trans (Nat.le_mul_of_pos_left t (pace_pos u)) (Nat.le_add_left _ _)

end WLMI.Skin.Final
end

/-! # Combining the costs of the two objectives -/
noncomputable section
namespace WLMI.Skin.Final
open Border LV Dummy Model

def unitFee (r n d c t : ℕ) := prepFee r n+2+4+(t+15+3*t+judgeFee r n d c)
def twoFee (r n d c t : ℕ) :=
  let f := unitFee r n d c t
  (maskSource r).cost+(f+f+(40+100*r)+50)+8

end WLMI.Skin.Final
end

/-! # Accounting for the extension and independent checks -/
noncomputable section
namespace WLMI.Skin.Final
open Model LV Scalar Dummy Border
variable {r n t H : ℕ} (Q : MM.Square)

def volume (n r d : ℕ) := n*r*MM.root r*(logR r)^d

theorem as_volume (c n r d : ℕ) : budget c d n r = c*volume n r d := by
  unfold budget volume; ring

theorem size_volume (hr : 0 < r) (n d : ℕ) : n*r ≤ volume n r d :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (log_pos hr) _))

theorem log_bound (h : n ≤ r^6) : logR n ≤ 6*logR r := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have hi : 2*r^6 ≤ (2*r)^6 := by rw [mul_pow]; gcongr; decide
  rw [mul_comm 6, pow_mul]
  exact ((Nat.mul_le_mul_left 2 h).trans hi).trans
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (2*r)) 6)

theorem small (hr : 0 < r) (hn : r ≤ n) :
    Rapid.small (Dummy.size r n) r ≤ 1156*volume n r 48 := by
  have hp := log_pos hr
  have hu : logR r+1 ≤ 2*logR r^48 := by
    have hh : logR r ≤ (logR r)^48 := le_self_pow₀ hp (by decide)
    omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (size_le hn)))
    hu).trans_eq (by unfold volume; ring)

theorem two_aux (hr : 0 < r) (hn : r ≤ n) (t : ℕ) :
    twoFee r n (Rapid.reduction Q r) (Rapid.product Q (Dummy.size r n) r) t ≤
    5000000*n*r + 2*Rapid.inspection Q (Dummy.size r n) r + 8*t := by
  have h1 := mask_fee r
  have h2 := size_le hn
  have h3 := Nat.mul_le_mul_right r h2
  have h4 := Nat.mul_le_mul_right r hn
  have h5 := Nat.le_mul_of_pos_right n hr
  unfold twoFee unitFee judgeFee prepFee Rapid.inspection
  dsimp only
  ring_nf at h1 h2 h3 h4 h5 ⊢; omega

end WLMI.Skin.Final
end

/-! # Cost of the initial change of basis -/
noncomputable section
namespace WLMI.Skin.Final
open Model LV Scalar Dummy Border
variable {r n t H : ℕ} (Q : MM.Square)

open WLMI.Flag WLMI.Flag.Tiers

def rank (r : ℕ) := 578*r

theorem root (hr : 0 < r) {s : ℕ} (hs : 0 < s) (h : s ≤ rank r) :
    MM.root s ≤ 50*MM.root r := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  refine (MM.root_bound hs).trans ?_
  rw [mul_pow]
  have := MM.root_sq r
  unfold rank at h
  norm_num; omega

def stretch (Q : MM.Square) (r : ℕ) := Gauss.stretch (a:=2) (d:=1) Q (2*(r+r))
def firstTime (Q : MM.Square) (n r : ℕ) := baseTime (stretch Q r) (Dummy.size r n) r

def startKit {K : Type} [Field K] [DecidableEq K] (hr : 0 < r) (n : ℕ) :
    Kit K (Dummy.size r n) r (firstTime Q n r) :=
  kit (Gauss.scheme (a:=2) (d:=1) Q (by decide) _) (Fast.stretch_pos (a:=2) (d:=1) Q _) hr _

theorem first_time (hr : 0 < r) (hn : r ≤ n) :
    firstTime Q n r ≤ 300000000000*MM.sqFactor Q*volume n r 34 := by
  have hu : stretch Q r ≤ 100*MM.sqFactor Q*MM.root r :=
    (Rapid.shorter Q (show 0 < r+r by omega)).trans
      ((Nat.mul_le_mul_left _ (root hr (by omega) (show r+r ≤ rank r by unfold rank; omega))).trans_eq
        (by ring))
  have hv : Dummy.size r n+r+1 ≤ 580*n := by have := size_le hn; omega
  have hw : logR r+1 ≤ 2*logR r^34 := by
    have hh : logR r ≤ logR r^34 := le_self_pow₀ (log_pos hr) (by decide)
    have := log_pos hr; omega
  calc
    _ ≤ 1000000*(100*MM.sqFactor Q*MM.root r)*(580*n)*(2*r)*(2*logR r^34) := by
      unfold firstTime baseTime; gcongr; omega
    _ ≤ _ := by unfold volume; ring_nf; omega

def offset (Q : MM.Square) (H : ℕ) :=
  2000*300000000000*MM.sqFactor Q + 20000000000 + 2*H

end WLMI.Skin.Final
end
