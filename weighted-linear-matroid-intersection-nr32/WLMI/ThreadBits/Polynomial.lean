import WLMI.ThreadBits.Numeric
import WLMI.SetupHeight.CheckedTrial

/-! # A polynomial controlling all three methods from a single solver estimate -/
noncomputable section
namespace WLMI.ThreadBits
open History Height FieldHeight Epilogue
variable {r n b d l M e k j s : ℕ}

def packet (M e k : ℕ) := (M+1)*k^(e+1)

def leading (Q : MM.Square) (N M e : ℕ) :=
  GateBits.scale Q * (4*((M+1)*(16*(scale N)^3)^(e+1)))^8

def exponent (e : ℕ) := 3*(e+1)*8

theorem packet_le (M e : ℕ) (hk : 2 ≤ k) : k ≤ packet M e k ∧ M*k^e ≤ packet M e k := by
  have hp : 0 < k := by omega
  exact ⟨(Nat.le_self_pow (Nat.succ_ne_zero e) k).trans (Nat.le_mul_of_pos_left _ (by omega)),
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hp (by omega))⟩

theorem uniform_fee (Q : MM.Square) (N M e s : ℕ)
    (h : Fits r n b d l (threshold N s)) :
    let k := threshold N s
    let j := leading Q N M e * s^exponent e
    k ≤ j ∧ M*k^e ≤ j ∧ GateBits.fee Q d b (M*k^e) ≤ j := by
  let k := threshold N s
  let j := leading Q N M e * s^exponent e
  have hk : 2 ≤ k := h.pos
  obtain ⟨h₁,h₂⟩ := packet_le M e hk
  have hd : d ≤ k := h.degree
  have hb : b ≤ k := h.bits
  have hem : GateBits.scale Q * (4*packet M e k)^8 = j := by
    unfold packet k threshold j leading exponent
    simp only [mul_pow,pow_mul,mul_assoc]
  have hf : GateBits.fee Q d b (M*k^e) ≤ j := by
    exact le_trans (Nat.mul_le_mul_left (GateBits.scale Q)
      (Nat.pow_le_pow_left (show 1+d+b+M*k^e ≤ 4*packet M e k by omega) 8)) hem.le
  have hlow : k ≤ j := by
    rw [← hem]
    exact (show k ≤ 4*packet M e k by omega).trans ((Nat.le_self_pow (by decide : 8 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by unfold GateBits.scale; omega)))
  exact ⟨hlow,(GateBits.fee_large Q d b _).trans hf,hf⟩

end WLMI.ThreadBits
