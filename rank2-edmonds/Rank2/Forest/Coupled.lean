import Rank2.Forest.Swing
import Rank2.Forest.RowDirectory

/-! Recompute two short lists of predicted rows. Arbitrary entries
of the original projected middle matrix can be read from the
interval's retained registers. -/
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


abbrev Duo (m : ℕ) := Both (Forecast.Rows m) (Forecast.Rows m)

def dual (D : Swing e) (M : Crossing e d n K) (y : Expansion.Columns m p K) : Duo m K :=
  (Forecast.table s.Y M.C M.R M.v,Forecast.table D.Z M.mid M.right y.1)

def compare (D : Swing e) (r : Link A e d n) (f : Rates) (j : Design m n p)
    (he : s.delay+e.size ≤ j.block) (w : Code A (Expansion.Columns m p)) :
    Code A (Duo m) :=
  .pair (Forecast.compute s.Y
    (r.old.depot (f.device j s.delay (by omega))).base)
    (Forecast.compute D.Z ((r.task f j he).switch w))

def predictionW (f : Rates) (j : Design m n p) :=
  Forecast.cost m (f.charge j) + Forecast.cost m (f.charge j)

def compareW (f : Rates) (j : Design m n p) :=
  predictionW f j + RowDirectory.price m

def compareH (f : Rates) (j : Design m n p) (h : ℕ) :=
  Forecast.high m (f.front j h)

theorem predicted_pair (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block) (hw : Ref g w a y) (hD : D.Valid g c M y) :
    Cost g (compare D r f j he w) a (dual D M y)
      (predictionW f j) (compareH f j h) := by
  have hv : Watching f j r.old (f.device j _ hc.start.length)
      g a c u h M.z M.x M.L M.C M.R M.v M.spool :=
    ⟨hc.start,hr.old,f.serves j hc.start.length hc.start.good.base hc.start.old⟩
  have hu := (hr.opened hc he).switched hw.meets hD.shaped.column
  have hw' : 1 ≤ f.charge j := (by decide : 1 ≤ 4).trans (f.fee _)
  exact ((Forecast.computed s.Y hv.depot.base hw').pair
    (Forecast.computed D.Z hu hw')).weaken le_rfl (max_le le_rfl le_rfl)

theorem compared (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (he : s.delay+e.size ≤ j.block) (hw : Ref g w a y) (hD : D.Valid g c M y) :
    Cost g (compare D r f j he w) a (dual D M y)
      (compareW f j) (compareH f j h) :=
  (predicted_pair hr hc he hw hD).weaken (Nat.le_add_right ..) le_rfl

def wMap (r : Link A e d n) : Code A (Mat (Line e.size) (Line m)) :=
  .seq (.seq (.seq r.factor .snd) .snd) .fst

def incoming (D : Swing e) (r : Link A e d n) (z : Code A (Duo m)) :
    Bank A D.Incoming (Line m) :=
  Contribution.read (Z := D.Z) s.tracks D.home e.flight.changes (Code.get r.old.old)
    (.seq z .fst) (.seq z .snd) (Code.get (wMap r))

variable {z : Code A (Duo m)}

theorem charged (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (hz : Cost g z a (dual D M y) 0 (compareH f j h)) :
    Delivers g (incoming D r z) a (D.rows M y) 20 (4*f.pivots j h+7) := by
  have ht : compareH f j h ≤ f.pivots j h :=
    (f.predict_rows ..).trans (f.rows_pivots ..)
  have hb := f.table_pivots j h
  have hh := hc.profile.low.trans ((f.h_table j h).trans hb)
  have hw : Small g (f.tableH j h) (Matrix.of M.factor.2.2.1) :=
    hc.motion.bounded.2.2.1
  have hu := hz.weaken le_rfl ht
  exact Contribution.delivered hu.left hu.right
    (hr.old.old.direct (hc.start.good.earlier.mono (f.rows_pivots ..)))
    (hr.factor.right.right.left.direct (hw.mono hb))
    hc.start.good.safe.prepared.valid hh

theorem bounded (hr : r.Reads g a M) (hc : M.Correct f j g c u h)
    (hz : Cost g z a (dual D M y) 0 (compareH f j h)) :
    Small g (f.rows j h) (D.rows M y) := by
  have ht := (f.table_front j h).trans (Forecast.increases m _)
  have hh := hc.profile.low.trans ((f.h_table j h).trans ht)
  have hw : Small g (f.tableH j h) (Matrix.of M.factor.2.2.1) :=
    hc.motion.bounded.2.2.1
  have hu := hr.factor.right.right.left.direct (hw.mono ht)
  have hl := hc.start.good.earlier
  have h₁ : Cost g (.seq z .fst) a (Forecast.table s.Y M.C M.R M.v) 0
      (Forecast.high m (f.front j h)) := hz.left
  have h₂ : Cost g (.seq z .snd) a (Forecast.table D.Z M.mid M.right y.1) 0
      (Forecast.high m (f.front j h)) := hz.right
  rintro (i|i|i|i|i|i|i) k
  · exact (Forecast.projected hc.start.good.safe.prepared.valid h₁ hu i k).small
  · exact hl _ _
  · exact (Contribution.unit_ok g a (i.1.val,i.2) k).small.trans
      (hh.trans (f.predict_rows ..))
  · exact hl _ _
  · exact hl _ _
  · exact (Contribution.looked h₁ hh i.val k).small.trans (f.predict_rows ..)
  · exact (Contribution.looked h₂ hh i.val k).small.trans (f.predict_rows ..)

end Swing
end Rank2.Forest.Epoch

