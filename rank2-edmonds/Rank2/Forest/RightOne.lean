import Rank2.OnlineCache.Reset
import Rank2.Forest.Feeding

/-! First terminal extension. The cache refresh uses the already
available displacement factors plus the new columns. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {A B : Wire} {a : A K} {b : B K} {g : Gauge K}
    {M : Crossing e d n K} {r : Link A e d n}

namespace Link
variable {q : Thin.Choice (Fin p)} {y : Top e q K}

def firstRows (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (q : Thin.Choice (Fin p))
    (hi : Fintype.card s.J ≤ 8*j.block) (hq : Fintype.card (First e q) ≤ 8*j.block) :
    Code A (Cup.Terminal m (entry e q)) :=
  .seq (.pair r.held (.pair r.factor r.old.right))
    (OnlineCache.right_reset j.chips j.room e.size_le hi hq (f.device j _ he) s.r (entry e q))

theorem firstRows_ok (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block) (hi : Fintype.card s.J ≤ 8*j.block)
    (hq : Fintype.card (First e q) ≤ 8*j.block) (hn : q.1 ≤ 2*e.size) :
    Meets ((firstRows r f j he q hi hq).run (height g) a) (Cup.packRight (entry e q) M.right)
      (f.upW j e.size (2*e.size)) (f.upH j h) := by
  have hd := (OnlineCache.right_reset_ok j.chips j.room e.size_le hi hq
    (f.device j _ he) s.r (entry e q)) K g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (hc.fresh he)
  have ht := (hr.held.pair (hr.factor.pair hr.old.right)).use hd
  exact ht.weaken (Cup.pay_mono ((Cup.grows s.r q.2).trans (by simpa using hn))) le_rfl

def up (f : Rates) (j : Design m n p) (r : Link A e d n)
    (he : s.delay+e.size ≤ j.block) : Flow A (Top e) :=
  (enroll f j r).retain.bind fun q =>
    if H : Fintype.card s.J ≤ 8*j.block ∧ Fintype.card (First e q) ≤ 8*j.block then
      .send q (.pair .snd (.seq .fst (firstRows r f j he q H.1 H.2)))
    else .fail

structure FirstReady (f : Rates) (j : Design m n p) (g : Gauge K) (h : ℕ)
    (M : Crossing e d n K) (q : Thin.Choice (Fin p)) (y : Top e q K) : Prop where
  bound : Fintype.card (First e q) ≤ s.spent + 2*e.size
  insert : Added f j g h M q y.1
  packed : y.2 = Cup.packRight (entry e q) M.right

def firstW (f : Rates) (j : Design m n p) (e : Departure s) :=
  f.feedW j (2*e.size) + f.upW j e.size (2*e.size)

def firstH (f : Rates) (j : Design m n p) (h : ℕ) :=
  max (f.feedH j h) (f.upH j h)

theorem up_ok (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block) (hb : s.spent + 2*e.size ≤ j.block) :
    Arrives g (up f j r he) a (FirstReady f j g h M) (firstW f j e) (firstH f j h) := by
  refine Arrives.bind (enrolled hr hc hb).retain ?_
  rintro q ⟨x,V⟩ ⟨hx,hV⟩
  change x = a at hx
  subst x
  have hn := hV.bound.trans (measure e).le
  have hi := hc.start.fits.right
  have hu : Fintype.card (First e q) ≤ s.spent+2*e.size := by
    rw [Fintype.card_sum,Fintype.card_fin]
    omega
  have H : Fintype.card s.J ≤ 8*j.block ∧ Fintype.card (First e q) ≤ 8*j.block := by omega
  rw [dite_eq_left H]
  have hs := firstRows_ok hr hc he H.1 H.2 hn
  have hv := (Ref.fst (B := Mat (First e q) (Fin p)) g a V).use hs
  have hw := pair_meets (Ref.snd (B := Mat (First e q) (Fin p)) g a V).meets hv
  exact Arrives.send (hw.weaken (zero_add _).le (max_eq_right (Nat.zero_le _)).le)
    ⟨hu,hV,rfl⟩

theorem FirstReady.interim (hy : FirstReady f j g h M q y)
    (hc : M.Correct f j g c u h) :
    Terminals.Interim s.origin s.tracks.banked M.spool.R₀ M.R M.right (Matrix.of y.1) :=
  Terminals.interim hc.start.good.terminal
    (Contribution.shift hc.motion.applied).2.2 hy.insert

end Link
end Rank2.Forest.Epoch

