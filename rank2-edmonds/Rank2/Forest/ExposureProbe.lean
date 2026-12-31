import Rank2.Forest.ExposureDesk

/-! A branch may inspect a normalized entry, a defect,
or one failed rectangle. A single extraction suffices. -/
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

open Frag

def panel : Tableau (Internal.Face 6) 6 := Sheet.panel (Sheet.view .arg)

def probe : Tag 6 → Code (Internal.Face 6) Flag
  | .edge x y => opposite (.isZero (panel.normalF x y 1 0))
  | .large x y => opposite (.isZero (panel.defectF x y))
  | .arc x r u t => both (opposite (.isZero (panel.normalF x r 1 0)))
      (opposite (both (Gate.direction panel x r u t) (Gate.direction panel r x t u)))

theorem probe_ok (p : Tag 6) (N : Surface 6 K) :
    val (probe p) N = true ↔ Tag.trueAt (normal N) p := by
  have he : panel.Models N N.lhs N.mid N.rhs :=
    Sheet.ev_panel (Sheet.view (.arg : Code (Internal.Face 6) _)) N
  cases p with
  | edge =>
    erw [probe,val_opposite,val_isZero,decide_eq_true_eq,he.normalEntry]; rfl
  | large =>
    erw [probe,val_opposite,val_isZero,decide_eq_true_eq,he.defect]; rfl
  | arc x r u t =>
    erw [probe,val_both,val_opposite,val_isZero,decide_eq_true_eq,he.normalEntry,
      val_opposite,val_both,Tag.trueAt,fits_cells]
    exact and_congr Iff.rfl (not_congr (and_congr (Gate.ev_direction he x r u t)
      (Gate.ev_direction he r x t u)))

def probeCap := max (cap (probe (.edge 0 1))) (max (cap (probe (.large 0 1)))
  (cap (probe (.arc 0 1 2 3))))

theorem probe_bound (p : Tag m) : cap (probe p.small) ≤ probeCap := by
  unfold probeCap
  cases p with
  | edge => exact le_max_left _ _
  | large => exact le_max_of_le_right (le_max_left _ _)
  | arc => exact le_max_of_le_right (le_max_right _ _)

def query (d k : ℕ) (p : Tag m) := (subF d k p.view).seq (probe p.small)

def queryW (k : ℕ) := subW k + probeCap
def queryH (k h : ℕ) := max (subH k h) (probeCap*(subH k h+1))

theorem query_ok (e : Data g h z u D) (p : Tag m) :
    Tests g (query d k p) (entry z u D) (Tag.trueAt (normal D.flat) p)
      (queryW k) (queryH k h) := by
  have hh := (sub_ok e p.view).fixed (probe p.small)
  exact ⟨_,hh.weaken (Nat.add_le_add_left (probe_bound p) _)
    (max_le_max le_rfl (Nat.mul_le_mul_right _ (probe_bound p))),
    (probe_ok _ _).trans (p.natural D.flat).symm⟩

end Rank2.Expose.Device

