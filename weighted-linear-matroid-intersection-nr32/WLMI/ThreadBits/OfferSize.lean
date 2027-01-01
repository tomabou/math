import WLMI.ThreadBits.OfferBase

/-! # A simultaneous bound on the dimensions of every selected product -/
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Offers
open WLMI.Epilogue WLMI.LV
variable {K : Type} [Field K] [DecidableEq K]
  {C : Machine K} {F : Design.Factory} {r n i l d T B J b j a m w N : ℕ}


def side (N i : ℕ) := (4*i)^(alpha N)

def bound (F : Design.Factory) (d T N i : ℕ) :=
  let x := side N i
  2*x+F.volume d T x x x

theorem side_poly (N : ℕ) : Poly (side N) :=
  ((Poly.const 4).mul Poly.id).pow (alpha N)

theorem bound_poly (F : Design.Factory) (d T N : ℕ) : Poly (bound F d T N) := by
  have h := side_poly N
  have z := (Poly.const 2).mul h
  have e := ((z.pow F.E).pow d).mul (Poly.const
    ((Weave.Tile.pad F.a d T+1)*(Weave.Tile.pad F.b d T+1)))
  exact z.add (e.mul (h.mul h))

theorem power_le (N : ℕ) (h : Domain r n) (hi : Dummy.size r n ≤ i) :
    2^(scaleLog N n) ≤ side N i := by
  have hr := (Dummy.size_ge r n).trans hi
  have hb : 2^logR r ≤ 4*i := by
    have ht : 2^logR r ≤ 2*(2*r) := MM.padded_side (by decide) (Nat.mul_pos (by decide) h.pos)
    omega
  have hN := h.scale_bound N
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (show scaleLog N n ≤ alpha N*logR r by omega)).trans ?_
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left hb _

theorem volume_le (F : Design.Factory) (d T : ℕ)
    (hj : J ≤ a) (hm : m ≤ a) (hn : n ≤ a) :
    F.volume d T J m n ≤ F.volume d T a a a := by
  unfold Design.Factory.volume Design.Factory.extra Design.Factory.depth
  gcongr


theorem dimensions (e : F.Scale d T) (hj : 1 ≤ J) (hT : T ≤ J)
    (hs : 2^J ≤ side N i) (hn : 1 ≤ n) (hw : 1 ≤ w)
    (hm : m ≤ 2^J) (hn' : n ≤ 2^J) (ha : w^200 ≤ m^93) (hw' : w^2 ≤ n) :
    let t := F.radius d T w
    let u := bound F d T N i
    m ≤ u ∧ n ≤ u ∧ w ≤ u ∧ t ≤ u ∧ Design.Factory.stretch d t ≤ u ∧
      F.volume d T J m n ≤ u ∧ F.N t ≤ u := by
  let t := F.radius d T w
  have sw := (Nat.le_self_pow (by decide : 2 ≠ 0) w).trans (hw'.trans hn')
  have ht := F.radius_small e hT sw
  have hd : J ≤ side N i := (Nat.lt_two_pow_self (n:=J)).le.trans hs
  have v := volume_le F d T hd (hm.trans hs) (hn'.trans hs)
  have hq := F.tall e hj hw ha hn
  have hN : F.N t ≤ Design.Factory.stretch d t := by
    have hv := e.fits t (Nat.le_add_right ..)
    omega
  dsimp only [bound]
  unfold t at hN
  omega

end WLMI.ThreadBits.Offers
