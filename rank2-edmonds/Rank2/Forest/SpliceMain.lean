import Rank2.OnlineCache.Reset
import Rank2.Forest.Stretch

/-! Update the main column caches after the main basis extension.
Charge the new representatives by the contraction's account. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {A B : Wire} {a : A K} {b : B K} {g : Gauge K}
    {M : Crossing e d n K} {r : Link A e d n}

open Link
variable {q t : Thin.Choice (Fin p)} {V : Supply e q t K}
    {y : Expansion.Columns m p K}

namespace Swing
variable {D : Swing e} {w : Code A (Expansion.Columns m p)}
    {l : Thin.Choice (Line m)} {U : Extended s.I (Line m) l K}


open Charge

def novelled (D : Swing e) := (novel (Y := s.Y) (Z := D.Z) D.home e.flight.changes).card

def risen (D : Swing e) := added s.Y D.Z + number (rise s.Y D.Z)

theorem extraHeight (D : Swing e) : D.risen ≤ e.usage D.Z := by
  have ha := (Draft.account D.o D.H.a).cost
  change added s.Y D.Z + _ + _ + _ + number (rise s.Y D.Z) ≤ drop s.Y D.Z at ha
  unfold risen Departure.usage
  omega

theorem extraCols (D : Swing e) : D.novelled ≤ e.usage D.Z := by
  have ha : D.novelled ≤ e.flight.changes.card + 4*drop s.Y D.Z :=
    (Draft.account D.o D.H.a).novel_bound _
  unfold Departure.usage
  omega

def share (D : Swing e) (l : Thin.Choice (Line m)) :
    Renovate s.Y D.Z s.e l.2 :=
  ⟨D.home,Draft.carries D.o D.H.a⟩

def renew (D : Swing e) (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (l : Thin.Choice (Line m))
    (hi : Fintype.card s.I ≤ 4*j.block) (hl : Fintype.card (SpaceIndex s l) ≤ 4*j.block) :
    Code A (Cup.Pair n D.Z (pivot s l)) :=
  .seq (.pair r.held (.pair r.factor r.old.cache))
    (OnlineCache.main_reset j.chips j.room e.size_le hi hl (f.device j _ he) s.Y D.Z s.e (pivot s l))

def renewW (f : Rates) (j : Design m n p) (D : Swing e) :=
  f.upW j e.size (3*e.usage D.Z)

theorem renewed (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block) (hD : D.Valid g c M y)
    (hU : Stretched f j g h M D y l U)
    (hi : Fintype.card s.I ≤ 4*j.block) (hl : Fintype.card (SpaceIndex s l) ≤ 4*j.block) :
    Meets ((D.renew r f j he l hi hl).run (height g) a)
      (Cup.pack D.Z (pivot s l) M.left M.mid) (renewW f j D) (f.upH j h) := by
  have hd := (OnlineCache.main_reset_ok j.chips j.room e.size_le hi hl
    (f.device j _ he) s.Y D.Z s.e (pivot s l)) K g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hc.fresh he)
  have ht := (hr.held.pair (hr.factor.pair hr.old.cache)).use hd
  have hs := (hD.paid hc).safe
  have hw := Cup.main_grows (hD.bond hc) hc.start.good.safe.canonical hs.canonical
    hs.prepared.valid.live s.e l.2
  refine ht.weaken (Cup.pay_mono (hw.trans ?_)) le_rfl
  rw [Fintype.card_fin]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ hU.amount) D.extraCols).trans (by omega)

end Swing
end Rank2.Forest.Epoch

