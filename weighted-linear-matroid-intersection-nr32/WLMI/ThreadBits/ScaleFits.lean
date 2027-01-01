import WLMI.ThreadBits.Scale

/-! # Bounds for the alphabet size, mixed alphabet, and conversion to coordinates -/
noncomputable section
namespace WLMI.ThreadBits
open History Height FieldHeight Epilogue
variable {r n b d l a k j s : ℕ}

structure Fits (r n b d l k : ℕ) : Prop where
  pos : 2 ≤ k
  rows : r ≤ k
  cols : n ≤ k
  bits : b ≤ k
  degree : d ≤ k
  width : l ≤ k
  loss : stepCost d+d ≤ k
  mask : mask_size r n b ≤ k
  letters : l*mask_size r n b+l ≤ k

theorem scale_fits (hp : 0 < s) (hr : r ≤ s) (hn : n ≤ s) (hb : b ≤ s)
    (hd : d ≤ s) (hl : l ≤ s) : Fits r n b d l (16*s^3) := by
  have h₂ := Nat.le_self_pow (by decide : 2 ≠ 0) s
  have h₃ := Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)
  have hm : mask_size r n b ≤ 5*s^2 := by
    have h := Nat.mul_le_mul hr hn
    rw [← sq] at h
    unfold mask_size
    omega
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_,by omega,?_⟩
  · unfold stepCost coeffCost
    calc
      _ ≤ s*(2*(3*s+2)+s)+s := by gcongr
      _ ≤ _ := by ring_nf; omega
  · calc
      _ ≤ s*(5*s^2)+s := Nat.add_le_add (Nat.mul_le_mul hl hm) hl
      _ ≤ _ := by ring_nf; omega

def threshold (N b : ℕ) := 16*(scale N * b)^3

end WLMI.ThreadBits
