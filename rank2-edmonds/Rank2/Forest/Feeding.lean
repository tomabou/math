import Rank2.Forest.Overflow

/-! Actual normalized extensions, shared by the terminal and main
spaces. The height of source rows differs from the height of the
input basis. Only the former enters the invariant. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K : Type} [Field K] [DecidableEq K]
    {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {A B : Wire} {a : A K} {b : B K} {g : Gauge K}
    {M : Crossing e d n K} {r : Link A e d n}

namespace Rates
variable (f j) {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
  [DecidableEq I] [DecidableEq J] [DecidableEq T]
  [Online.Address I] [Online.Address J] [Online.Address T]

def feedW (t : ℕ) := Feeder.work f.pivot f.η m j.step j.w t

def feedH (h : ℕ) := f.buildP.eval (m+j.H+(4*f.pivots j h+7))

def upW (k t : ℕ) := Cup.pay f.c j.step j.w k t

def upH (h : ℕ) := f.cacheP.eval (f.tableH j h+j.H+m)

def fill (e : I → J) (y : Bank A I J) (t : Bank A T J) : Flow A (Extended I J) :=
  match j.chips with
  | some a => OnlineFeed.route f.feedKit a.query a.update e y t rfl
  | none => (OnlineFeed.fallback f.feeder j.room f.limit e y t).choose

variable {f j}
theorem filled {w : ℕ} {e : I → J} {y : Bank A I J} {t : Bank A T J}
    {Y : Matrix I J K} {N : Matrix T J K}
    (hi : Fintype.card I ≤ 8*j.block) (hj : Fintype.card J ≤ 8*width m)
    (ht : Fintype.card T ≤ 8*j.block)
    (hy : Delivers g y a Y 4 (f.pivots j h))
    (hn : Delivers g t a N w (4*f.pivots j h+7)) (hw : w ≤ 20)
    (hr : Reduced e Y) (hs : Source g (f.rows j h) Y)
    (hm : Small g (f.rows j h) N) :
    Arrives g (f.fill j e y t) a
      (fun q V => Enlarged g (f.rows j h) e Y N q (Matrix.of V))
      (f.feedW j (Fintype.card T)) (f.feedH j h) :=
  by
    have hf : Feeder.Runs (f.fill j e y t) e y t f.pivot f.η m j.block j.step j.w j.H f.buildP := by
      unfold fill
      cases j.chips with
      | some v => exact OnlineFeed.routed f.feeder j.room f.limit v.ask v.renew rfl
      | none => exact (OnlineFeed.fallback f.feeder j.room f.limit e y t).choose_spec
    exact hf hi hj ht K g a _ _ Y N (hy.weaken le_rfl (by omega))
      (hn.weaken hw le_rfl) hr hs hm

end Rates

namespace Link
abbrev First (_e : Departure s) (q : Thin.Choice (Fin p)) := s.J ⊕ Fin q.1

def entry (e : Departure s) (q : Thin.Choice (Fin p)) : First e q → Fin p :=
  Sum.elim s.r q.2

abbrev Top (e : Departure s) (q : Thin.Choice (Fin p)) :=
  Both (Mat (First e q) (Fin p)) (Cup.Terminal m (entry e q))

def incoming (r : Link A e d n) : Code A (Mat (Line e.size) (Fin p)) :=
  .seq (.seq (.seq r.factor .snd) .snd) .snd

def enroll (f : Rates) (j : Design m n p) (r : Link A e d n) :
    Flow A (Extended s.J (Fin p)) :=
  f.fill j s.r (Code.get r.old.west) (Code.get r.incoming)

abbrev Added (f : Rates) (j : Design m n p) (g : Gauge K) (h : ℕ)
    (M : Crossing e d n K) (q : Thin.Choice (Fin p))
    (V : Mat (First e q) (Fin p) K) :=
  Enlarged g (f.rows j h) s.r M.spool.W (Matrix.of M.factor.2.2.2) q (Matrix.of V)

theorem measure (e : Departure s) : Fintype.card (Line e.size) = 2*e.size := by
  simp [Line,mul_comm]

theorem enrolled (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (hb : s.spent + 2*e.size ≤ j.block) :
    Arrives g (enroll f j r) a (Added f j g h M) (f.feedW j (2*e.size)) (f.feedH j h) := by
  have hw : Ref g r.incoming a M.factor.2.2.2 := hr.factor.right.right.right
  have hm : Small g (f.tableH j h) (Matrix.of M.factor.2.2.2) :=
    hc.motion.bounded.2.2.2
  have hi := hc.start.fits.right
  have hp := j.right
  have hs := hc.start.good
  rw [← measure e]
  refine Rates.filled (w := 4) (by omega) (by rw [Fintype.card_fin];omega)
    (by rw [measure];omega) (hr.old.west.direct (hs.east hp)) ?_ (by decide)
    hs.reduced hs.west (hm.mono (f.table_rows j h))
  exact hw.direct (hm.mono ((f.table_pivots j h).trans (by omega)))

end Link
end Rank2.Forest.Epoch

