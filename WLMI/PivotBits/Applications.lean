import WLMI.PivotBits.Bounds
import WLMI.Reduction.Layout

/-! # Ordinary augmentation and the masked aggregation pass -/
noncomputable section
namespace WLMI.PivotBits
open Matrix Gauss Height
variable {K : Type} [Field K] {d h n b : ℕ} {g : Gauge K}

def ordinary (A : Tab K d n) (xs : List (Fin d × Fin n)) : Tab K d n :=
  xs.foldl (fun y p => WLMI.pivot y p.1 p.2) A

theorem ordinary_trace {X A : Mat K d n} (t : Trace X A) (xs : List (Fin d × Fin n)) :
    Trace X (Matrix.of (ordinary A xs)) := by
  induction xs generalizing A with
  | nil => exact t
  | cons p xs ih => exact ih (t.total p.1 p.2)

theorem fallback {A : Mat K d n} (ha : Table g A b) (xs : List (Fin d × Fin n)) :
    Table g (Matrix.of (ordinary A xs)) (budget g d b) := by
  simpa only [Fintype.card_fin] using (ordinary_trace .start xs).bound ha

open Reduce Elim
variable [DecidableEq K]

def vectors (V : Fin h → Reduce.Vector K d) : Mat K d h :=
  .of fun i a => V a i

theorem streaming (V : Fin h → Reduce.Vector K d) (xs : List (Fin h)) :
    Stream (vectors V) (Matrix.of (xs.foldr (Elim.ingest V) (Elim.beginState K d h)).1) := by
  induction xs with
  | nil => exact .start
  | cons a xs ih =>
    let z := xs.foldr (Elim.ingest V) (Elim.beginState K d h)
    change Stream (vectors V) (Matrix.of (Elim.ingest V a z).1)
    dsimp only [Elim.ingest]
    cases hq : Elim.seek (Elim.act z.1 (V a)) with
    | none => exact ih
    | some i => exact ih.step i a

/-- The bit bound holds for any order and every outcome of the masks. -/
theorem masked {V : Fin h → Reduce.Vector K d} (hv : Table g (vectors V) b)
    (xs : List (Fin h)) :
    Table g (Matrix.of (xs.foldr (Elim.ingest V) (Elim.beginState K d h)).1) (budget g d b) := by
  simpa only [Fintype.card_fin] using (streaming V xs).bound hv

end WLMI.PivotBits
