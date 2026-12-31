import Rank2.OnlineSchedule.Schedule
import Rank2.OnlineSchedule.Blueprint
import Rank2.OnlineDelay.Enhance

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSchedule
open Online Online.Ordinal
open Forest Forest.Epoch OnlineDelay MM
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t l : ℕ} {f : Rates} {j : Design m n p} {s : Bool}
    {h : Hardware} {β x : ℝ}

structure Placed (h : Hardware) (s : Bool) (β x : ℝ) (a l : ℕ)
    (j : Design m n p) : Prop where
  single : s = j.single
  gap : a = j.gap
  row : side (width m) β = j.block
  col : side (width m) x = j.step
  height : j.H ≤ l*width m
  connected : ∃ v, j.chips = some (chips h m j.block j.step v)

structure Supply (f : Rates) (c t : ℕ) where
  feed : UniformMM.Config
  feedEq : feed = f.feedKit
  panel : UniformMM.Config
  panelEq : panel = f.panelKit
  control : Controls f c t

@[macro_inline] def access (u : Controls f c t)
    (v : Chips m j.block j.step j.w j.dense j.H) (hv : j.chips = some v)
    (b d : ℕ) (hb : b = j.block) (hd : d = j.step)
    (a : ℕ) (ha : a ≤ j.block) : Access (f.device j a ha) c t := by
  unfold Rates.device
  rw [u.uses,hv]
  have q := u.run.access v.query m n p b d a
  rw [hb,hd] at q
  exact q

@[macro_inline] def materialize (u : Controls f c t)
    (v : Chips m j.block j.step j.w j.dense j.H) (hv : j.chips = some v)
    (b : ℕ) (hb : b = j.block)
    (k a : ℕ) (hk : k ≤ m) (ha : a ≤ j.block+k) :
    EC (f.full j hk ha) c t := by
  unfold Rates.full
  rw [u.uses,hv]
  have q := u.run.materialize v.total m n p b k a
  rw [hb] at q
  exact q

@[macro_inline] def Control (h : Hardware) (b d : ℕ)
    (hb : b = j.block) (hd : d = j.step)
    (hv : ∃ v, j.chips = some (chips h m j.block j.step v)) :
    Chips m j.block j.step j.w j.dense j.H where
  query := ⟨h.query,boost*width m,8*d⟩
  update := ⟨h.update,boost*width m,8*d⟩
  total := ⟨h.total,boost*width m,8*b⟩
  ask := by subst b d; exact hv.choose.1
  renew := by subst b d; exact hv.choose.2.1
  fill := by subst b d; exact hv.choose.2.2

theorem connected (h : Hardware) (b d : ℕ)
    (hb : b = j.block) (hd : d = j.step)
    (hv : ∃ v, j.chips = some (chips h m j.block j.step v)) :
    j.chips = some (Control h b d hb hd hv) := by
  subst b d
  exact hv.choose_spec

@[macro_inline] def physical (u : Supply f c t) (h : Hardware) (s : Bool) (a : ℕ)
    (v : Placed h s β x a l j) (b d : ℕ)
    (hb : b = side (width m) β) (hd : d = side (width m) x) :
    Blueprint f j c t := by
  let w := Control h b d (hb.trans v.row) (hd.trans v.col) v.connected
  have he : j.chips = some w :=
    connected h b d (hb.trans v.row) (hd.trans v.col) v.connected
  exact ⟨u.feed,u.feedEq,u.panel,u.panelEq,s,v.single,Tariffs.cap m a,
    congrArg (Tariffs.cap m) v.gap,b,hb.trans v.row,a,v.gap,d,hd.trans v.col,
    w,he,fun t ht => access u.control w he b d (hb.trans v.row) (hd.trans v.col) t ht,
    materialize u.control w he b (hb.trans v.row)⟩

end Rank2.OnlineSchedule


