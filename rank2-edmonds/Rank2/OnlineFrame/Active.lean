import Rank2.OnlineFrame.Runner
import Rank2.OnlineFrame.Room
import Rank2.OnlineFrame.Offices

/-! Instantiate a nonempty update from the three computed directories.
All logical sets of labels are replaced by constant-time accessor maps. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

open Forest.Space Forest.Frame.Padding Numbered
variable (s : Turn I J T) {y : Bank A I J} {z : Bank A (I ⊕ T) J}

variable [Fintype I] [Fintype J] [Fintype T] [Address I] [Address J] [Address T]
  [DecidableEq I] [DecidableEq J] [DecidableEq T]
  [Numbered T] [Listing T] [Numbered J] [Listing J] [Ranked T] [Ranked J]
  {r : Input A s.Past J}

@[macro_inline] def active (d : Offices s)
    (he : 0 < Fintype.card s.Next) (L : Labels s.Past J)
    (u : Inputs r c b) (v : ∀ i j, EC (y i j) c b) (w : ∀ i j, EC (z i j) c b)
    (hc : 5*b+1600 ≤ c) (hj : Listing.fee J ≤ 32) (ht : Listing.fee T ≤ 16) :
    FF (s.update L r y z) (c+64) (Fintype.card s.Next+143) := by
  letI := d.all.rows.number
  letI := d.all.list.listing
  letI := d.all.rows.ranked
  letI := d.added.rows.number
  letI := d.added.list.listing
  letI := d.added.rows.ranked
  letI := d.fresh.rows.number
  letI := d.fresh.list.listing
  letI := d.fresh.rows.ranked

  have hf : Listing.fee s.Steps ≤ 32 := by
    change 1+(Listing.fee T + 1+1)+1 ≤ 32
    omega
  let t := repaired s (by rw [size_card];exact he) L u v w hc (show 1 ≤ 32 by decide) hj hf
  exact (expose readNames t).mono le_rfl (by rw [size_card])

end Rank2.OnlineFrame
