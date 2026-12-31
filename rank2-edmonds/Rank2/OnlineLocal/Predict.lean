import Rank2.OnlineLocal.MeterSum
import Rank2.Forest.ProjectionRun
import Rank2.Auto.Emit

/-! Predict forest row weights from the displayed parent vector.
The number of simultaneous squarings is itself computed by charged
doubling and a count, rather than by a search over natural numbers. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Predict
open Online Forest PredictionCode
variable {m p c b : ℕ} {A : Wire} {f : Bank A (Line m) (Line m)} {r : Bank A (Line m) Unit}

def square (m : ℕ) : EC (Products.squareAll m) 128 7 := by emit_ec

def powers (m : ℕ) : (n : ℕ) → EC (Products.fill m n) 128 (8*n+1)
  | 0 => EC.arg
  | n+1 => ((powers m n).seq (square m)).pad (by omega)

def lift (m : ℕ) : EC (Products.fill m (Forest.levels m)) 128 (2*price m+8) := by
  let t := Layers.binary (m+1)
  let e := (powers m (t.val+1))
  have hs : t.val+1 = Forest.levels m := by
    rw [Forest.levels,Rank2.width,Nat.add_comm 1 m]
    exact congrArg (·+1) (Layers.binary_ok _).1
  have he : t.val+1 = Sparse.levels m := congrArg (·+1) (Layers.binary_ok _).1
  have hl : price (m+1) ≤ price m+128 := by
    have h : m+1+1 ≤ 2*(m+1) := by omega
    have hy := Nat.log_mono_right (b:=2) h
    rw [Nat.mul_comm 2,Nat.log_mul_base (by decide) (by omega)] at hy
    unfold price Sparse.levels
    omega
  exact ((EC.charge _ (Layers.binary_ok (m+1)).2 e).pad (b:=2*price m+8)
    (by have h := price_pos m; unfold price at *; omega)).relabel (by rw [hs])

@[macro_inline] def labels (a : Fin m → Fin m) (ef : ∀ i j, EC (f i j) c b)
    (er : ∀ i j, EC (r i j) c b) (hc : 2*b+128 ≤ c) :
    EC (PredictionCode.labels (Forecast.setup a f r)) c 2 := by
  unfold PredictionCode.labels
  refine EC.tab (a:=0) (fun i => ?_) (by rw [Auto.feeFin];omega)
  dsimp only [Forecast.setup]
  emit_ec [ef,er]

@[macro_inline] def rows (a : Fin m → Fin m) (er : ∀ i j, EC (r i j) c b)
    (hc : 2*b+128 ≤ c) : EC (PredictionCode.rows (Forecast.setup a f r)) c 2 := by
  unfold PredictionCode.rows
  refine EC.tab (a:=2) (fun i => EC.tab (a:=0) (fun j => ?_) ?_) ?_
  · dsimp only [Forecast.setup]
    emit_ec [er]
  all_goals rw [Auto.feeFin];omega

@[macro_inline] def create (a : Fin m → Fin m) (ef : ∀ i j, EC (f i j) c b)
    (er : ∀ i j, EC (r i j) c b) (hc : 2*b+128 ≤ c) :
    EC (Forecast.create a f r) c (2*price m+20) := by
  let u := ((EC.pair .snd (labels a ef er hc)).seq
    ((lift m).mono (by omega) le_rfl)).keep (rows (f:=f) a er hc)
  exact (EC.keep (EC.tab (fun i => EC.addr (a i) (by omega))
    (by rw [Auto.feeFin];omega)) u).pad (by rw [Auto.feeFin];omega)

end Rank2.OnlineLocal.Predict
