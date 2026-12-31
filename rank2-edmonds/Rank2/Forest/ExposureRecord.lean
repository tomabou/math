import Rank2.Forest.ExposureState

/-! Materializing a shift requires just one correction frame.
At a block boundary one rectangular product refreshes the base. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Device
open Internal Internal.Cut Play
open Pencil Transfer
open scoped Classical

variable {m d k i j n w h c b' U : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Left m K} {C R : Mid m K} {b : Right m K} {x y r t : Fin m}
  {g : Gauge K} {z : Fin d → K} {u : Fin m → K} {D : Book m k K}
  {G : Roads m} {S : Schedule m} {σ : Fin 6 → Fin m} {M : Surface m K}

open Internal.Bridge (spike)
variable {s : K} {l : Fin k} {H N : ℕ} {F : Book.Rebuild m k}

abbrev App (d m k : ℕ) := Both (Desk d m k) Scalar

def addF (d k : ℕ) (x : Fin m) : Code (App d m k) (Point m) :=
  let p := Code.seq (.fst : Code (App d m k) _) (incumbent d m k)
  .write p (.addr x) (.add (p.atIdx x) .snd)

def recordF (d : ℕ) (l : Fin k) (x : Fin m) : Code (App d m k) (Desk d m k) :=
  .pair (.seq .fst .fst) (.pair (addF d k x)
    (Book.append (.seq .fst (ledger d m k)) l x .snd))

def recordW (m k : ℕ) := 5+Book.appendW m k
def recordH (k h : ℕ) := max (h+h+3) (Book.appendH k h)

theorem record_ok (e : Data g h z u D) (hs : height g s ≤ h) (l : Fin k) (x : Fin m) :
    Cost g (recordF d l x) (entry z u D,s) (entry z (u+spike x s) (D.record l x s))
      (recordW m k) (recordH k h) := by
  have hp := Cost.fst (D := Scalar) e.all s
  have hq : Cost g (.snd : Code (App d m k) Scalar) (entry z u D,s) s 0 h :=
    Cost.snd _ hs
  have hz := hp.left
  have hu := hp.seq e.middle
  have hd := hp.seq e.last
  rw [max_self] at hu hd
  have hh := hu.write ((hu.get x).add hq) x
  rw [←Bridge.spike_update,add_sub_cancel_left] at hh
  exact (hz.pair (hh.pair (Book.append_ok hd hq l x))).weaken
    (by unfold recordW; omega) (by unfold recordH; omega)

def resetF (d : ℕ) (F : Book.Rebuild m k) : Code (Desk d m k) (Desk d m k) :=
  .pair .fst (.pair (incumbent d m k) ((ledger d m k).seq (Book.rebuild F)))

theorem reset_ok (e : Data g h z u D) (hf : MM.Valid F w H)
    (hi : m*2+1 ≤ N) (hk : k*2 ≤ N) :
    Cost g (resetF d F) (entry z u D) (entry z u (Book.blank D.flat k))
      (Book.rebuildW m k w) (Book.denseH N H h) := by
  have hc := e.last.seq (Book.rebuild_ok e.low hf hi hk)
  exact (e.fst.pair (e.middle.pair hc)).weaken (by omega) (by unfold Book.denseH; omega)

end Rank2.Expose.Device

