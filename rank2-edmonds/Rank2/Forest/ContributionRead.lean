import Rank2.Forest.Contribution
import Rank2.Forest.Projected
import Rank2.Meso.Delayed

/-! Every source row uses only a constant number of table lookups. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Contribution
open Internal Charge Space Meso.Delay Code Run PredictionCode
open scoped Classical

variable {m n p s h : ℕ} {K : Type} [Field K] [DecidableEq K]
    {O Y Z : Memory m p} {H : Tracks O Y} {f : Y.nodes → Z.nodes}
    {S : Finset Y.nodes} {L : Matrix (Fin n) (Line m) K}
    {A C D : Mid m K} {b d : Right m K} {R : EntryTable m p K}
    {g : Gauge K} {B : Wire} {x : B K} {y z : Code B (Forecast.Rows m)}
    {E : Matrix (Line s) (Line m) K} {w : Bank B (Line s) (Line m)}
    {a : Bank B (Line m) (Line m)}

def look (Y : Memory m p) (y : Code B (Forecast.Rows m)) :
    Bank B Y.nodes (Line m) :=
  fun i j => if Y.forest.set i j.1 then .atIdx (.atIdx y j.1) j.2 else .lit false

theorem looked (hy : Cost g y x (measured Y.cover.parent C b (levels m)) 0 h)
    (hh : 2 ≤ h) (i : Y.nodes) (j : Line m) :
    Gives g (look Y y i j) x ((Y.forest.tree i).predicted C b () j) 4 h := by
  unfold look
  split
  · next hj => exact Forecast.on_tree hy i hj
  · next hj =>
    rw [Tree.predicted,Matrix.of_apply,ite_eq_right hj]
    exact (Gives.zero g x).weaken (by decide) hh

def unit (B : Wire) (i : Line m) (j : Line m) : Code B Scalar := .lit (decide (j = i))

theorem unit_ok (g : Gauge K) (x : B K) (i j : Line m) :
    Gives g (unit B i j) x (covSpike i 1 () j) 1 2 := by
  by_cases he : j = i
  · simp only [unit,he,decide_true,covSpike,Matrix.of_apply,↓reduceIte]
    exact Gives.one _ _
  · simp only [unit,he,decide_false,covSpike,Matrix.of_apply,↓reduceIte]
    exact Gives.zero _ _

def read (H : Tracks O Y) (f : Y.nodes → Z.nodes) (S : Finset Y.nodes)
    (a : Bank B (Line m) (Line m)) (y z : Code B (Forecast.Rows m))
    (w : Bank B (Line s) (Line m)) : Bank B (Rows s H f S) (Line m) :=
  Sum.elim (Forecast.project Y.cover w y)
    (Sum.elim (fun i => a (i.1.val,i.2))
    (Sum.elim (fun i => unit B (i.1.val,i.2))
    (Sum.elim (fun i => a (i.1.val,i.2))
    (Sum.elim (fun i => a (O.forest.inPivot i.val))
    (Sum.elim (fun i => look Y y i.val)
      (fun i => look Z z i.val))))))

theorem delivered (hy : Cost g y x (measured Y.cover.parent C b (levels m)) 0 h)
    (hz : Cost g z x (measured Z.cover.parent D d (levels m)) 0 h)
    (ha : Delivers g a x A 4 h) (hw : Delivers g w x E 4 h)
    (hv : Y.forest.Valid C b R) (hh : 2 ≤ h) :
    Delivers g (read H f S a y z w) x (table H f S A C D b d E) 20 (4*h+7) := by
  rintro (i | i | i | i | i | i | i) j
  · exact Forecast.projected hv hy hw i j
  · exact (ha _ _).weaken (by decide) (by omega)
  · exact (unit_ok g x (i.1.val,i.2) j).weaken (by decide) (by omega)
  · exact (ha _ _).weaken (by decide) (by omega)
  · exact (ha _ _).weaken (by decide) (by omega)
  · exact (looked hy hh i.val j).weaken (by decide) (by omega)
  · exact (looked hz hh i.val j).weaken (by decide) (by omega)

variable {T : Mid m K} {σ : Fin s ↪ Fin m} {u v : Fin m → K} {F : Change m n p s K}

omit [DecidableEq K] in
theorem shift (ha : Applied L C R T σ u v F) :
    Spans (Matrix.of F.2.2.1) (Transfer.moveL C T L - L) ∧
    Spans (Matrix.of F.2.2.1) (Transfer.advance C T - C) ∧
    Spans (Matrix.of F.2.2.2) (Transfer.moveR C T R - R) := by
  refine ⟨⟨_,ha.left.trans ?_⟩,⟨_,ha.core.trans ?_⟩,⟨_,ha.right.trans ?_⟩⟩
  all_goals simp [Transfer.moveL,Transfer.advance,Transfer.moveR]

end Rank2.Forest.Contribution
