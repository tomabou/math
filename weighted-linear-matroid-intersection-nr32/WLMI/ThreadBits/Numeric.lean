import WLMI.ThreadBits.ScaleFits

/-! # Scale of one ordinary trial -/
noncomputable section
namespace WLMI.ThreadBits
open History Height FieldHeight Epilogue
variable {r n b d l a k j s : ℕ}

private theorem assemble {x m : ℕ}
    (hr : 0 < r) (hu : r ≤ x) (hb : b ≤ x) (hn : n ≤ 578*x)
    (hw : l + 1 ≤ 2*m) (hd : d ≤ 2*l) (hq : s = 578*x+4*m) :
    Fits r n b d l (16*s^3) := by
  apply scale_fits <;> omega

theorem scheduled (h : Domain r n) (N : ℕ) (A B : Tab ℚ r n) (w : Fin n → ℚ) :
    Fits r (Dummy.size r n) (matrixBits A B) (Setup.degree (width N n))
      (width N n) (threshold N (inputBits A B w)) := by
  let x := inputBits A B w
  have hp : 0 < width N n := by unfold width Flag.Tiers.samples; omega
  have hd := Setup.degree_le hp
  have hl : LV.logR r ≤ 2*r := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hu : r ≤ x := by unfold x inputBits; omega
  have hv : n ≤ x := by unfold x inputBits; omega
  have hb : matrixBits A B ≤ x := by unfold x inputBits; omega
  have hn : Dummy.size r n ≤ 578*x :=
    (Dummy.size_le h.fit).trans (Nat.mul_le_mul_left _ hv)
  have hw : width N n + 1 ≤ 2*(beta N*x) := by
    apply (h.width_bound N).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hq : scale N*x = 578*x + 4*(beta N*x) := by unfold scale; ring
  exact assemble h.pos hu hb hn hw hd hq

end WLMI.ThreadBits
