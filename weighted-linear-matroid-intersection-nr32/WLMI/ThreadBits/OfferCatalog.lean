import WLMI.ThreadBits.OfferSize

/-! # Charging the two orientations of the actual stock on every field -/
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Offers
open WLMI.Epilogue WLMI.LV
variable {K : Type} [Field K] [DecidableEq K]
  {C : Machine K} {F : Design.Factory} {r n i l d T B J b j a m w N : ℕ}


theorem stock (e : F.Scale d T) (hj : 1 ≤ J) (hT : T ≤ J) (hl : 2*J ≤ l)
    (f : F.overhead d T J ≤ J^B) (hs : 2^J ≤ side N i)
    (s : Weave.Good K l) (hc : CatalogBound F d (bound F d T N i) b j C s) :
    Mixed.Stock C s b j (Setup.Offer.stock F e hj hT hl f) := by
  intro m n w hm hn hw sm sn a c
  have sw := (Nat.le_self_pow (by decide : 2 ≠ 0) w).trans (c.trans sn)
  have h := F.radius_small e hT sw
  have hp : 0 < F.volume d T J m n :=
    (Nat.mul_pos hm hn).trans_le (F.volume_large _ _ hj m n)
  have hl' : 0 < l := by omega
  have qual := F.qualified e hw a c h hl' hl
  obtain ⟨x,y,z,t,q,p,u⟩ := dimensions e hj hT hs hn hw sm sn a c
  exact hc hp hl' qual x y z t q p u

end WLMI.ThreadBits.Offers
