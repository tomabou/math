import WLMI.SetupHeight.GateDecode
import WLMI.SetupHeight.TallFinish

/-! # A polynomial conversion from an extension bound to rational instruction charges -/
noncomputable section
namespace WLMI.GateBits
open WLMI.History WLMI.Height WLMI.FieldHeight
open WLMI.Uniform.Rational
variable {b k d s : ℕ}

def scale (Q : MM.Square) := 40+16*(GaussBits.factor (a:=2) (d:=1) Q)

def fee (Q : MM.Square) (d b k : ℕ) := scale Q*(1+d+b+k)^8

theorem fee_mono (Q : MM.Square) (d b : ℕ) : Monotone (fee Q d b) := by
  intro a k h
  unfold fee
  gcongr

theorem expanded_le (hd : d ≤ s) (hk : k ≤ s) (hs : 0 < s) :
    expanded d k ≤ 15*s^3 := by
  have h₁ := Nat.le_self_pow (by decide : 3 ≠ 0) s
  have h₂ := Nat.pow_le_pow_right hs (by decide : 2 ≤ 3)
  calc
    _ ≤ expanded s s := by unfold expanded stepCost coeffCost; gcongr
    _ ≤ _ := by unfold expanded stepCost coeffCost; ring_nf; omega

theorem shift_le (hd : d ≤ s) (hk : k ≤ s) (hb : b+1 ≤ s) (hs : 0 < s) :
    shiftCost d ((b+1)*expanded d k) ≤ 27*s^4 := by
  have h₁ := Nat.le_self_pow (by decide : 4 ≠ 0) s
  have h₂ := Nat.pow_le_pow_right hs (by decide : 2 ≤ 4)
  have h₃ := Nat.pow_le_pow_right hs (by decide : 3 ≤ 4)
  have he := expanded_le hd hk hs
  calc
    _ ≤ shiftCost s (s*(15*s^3)) := by unfold shiftCost; gcongr
    _ ≤ _ := by unfold shiftCost; ring_nf; omega

theorem fee_covers (Q : MM.Square) (d b k : ℕ) :
    let h := shiftCost d ((b+1)*expanded d k)
    3*d+2 ≤ fee Q d b k ∧ h ≤ fee Q d b k ∧
      GaussBits.price (a:=2) (d:=1) Q d h ≤ fee Q d b k := by
  let s := 1+d+b+k
  have hs : 0 < s := by unfold s; omega
  have hd : d ≤ s := by unfold s; omega
  have h₁ := Nat.le_self_pow (by decide : 8 ≠ 0) s
  have h₂ := Nat.pow_le_pow_right hs (by decide : 4 ≤ 8)
  have h₃ := Nat.le_self_pow (by decide : 2 ≠ 0) s
  have ht := shift_le hd (k:=k) (b:=b) (by unfold s; omega) (by unfold s; omega) hs
  dsimp only
  unfold fee scale
  rw [add_mul]
  change 3*d+2 ≤ 40*s^8+_ ∧ _ ≤ 40*s^8+_ ∧ _ ≤ 40*s^8+_
  refine ⟨by omega,by omega,?_⟩
  have hv : shiftCost d ((b+1)*expanded d k) ≤ 23*(2*s^2)^2 := by
    apply ht.trans
    ring_nf
    omega
  have hp := GaussBits.price_le (a:=2) (d:=1) Q (by omega : d ≤ 2*(2*s^2)) hv (by positivity)
  apply hp.trans
  refine le_trans ?_ (Nat.le_add_left _ _)
  change GaussBits.factor (a:=2) (d:=1) Q * (2*s^2)^4 ≤
    (16*GaussBits.factor (a:=2) (d:=1) Q)*s^8
  exact le_of_eq (by ring)

end WLMI.GateBits
end
