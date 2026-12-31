import Rank2.UniformForest.BenchFee
import Rank2.UniformForest.BenchCounter
import Rank2.UniformForest.PivotClassify
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical


open OnlineRename Link
variable {e : Departure s} {D : Swing e} {H : Draft.Shape e.flight.ledger}


open OnlineSchedule OnlineAssets
namespace Handover
variable {B₀ : Berth m p} {q u : Thin.Choice (Fin p)} {l : Thin.Choice (Line m)}
    {g : Curtain D.Z (Swing.pivot s l)}

open Swing 
universe u₀
variable {ι : Type u₀} {α : Type 1} {V : ι → Wire} {z : α → ι}
    {R : Flow A V} {N : ℕ}


abbrev MainIndex (s : Lane m p) (l : Thin.Choice (Line m)) :=
  Indexed (SpaceIndex s l) inferInstance

abbrev SideIndex (e : Departure s) (q u : Thin.Choice (Fin p)) :=
  Indexed (Second e q u) inferInstance

theorem extends_ok {I : Type} [Fintype I] {key : Address I}
    (x : Indexed I key) (u : ℕ) (hu : fee x + 2 ≤ 32)
    (h : Fintype.card I + u ≤ N) : OnlineLocal.Charge (extend x u hu) (cost N) :=
  ⟨(extend_ok x u hu).work.trans (cost_mono h),
    Nat.eq_zero_of_le_zero (extend_ok x u hu).peak⟩

@[macro_inline] def nextMain (v : Resident s) (l : Thin.Choice (Line m)) :
    Run (MainIndex s l) :=
  extend v.rows l.1 (by rw [v.leftFee];decide)

theorem main_size (l : Thin.Choice (Line m)) :
    Fintype.card (SpaceIndex s l) = Fintype.card s.I + l.1 := by
  change Fintype.card (s.I ⊕ Fin l.1) = _
  rw [Fintype.card_sum,Fintype.card_fin]

theorem side_size (e : Departure s) (q u : Thin.Choice (Fin p)) :
    Fintype.card (Second e q u) = Fintype.card s.J + q.1 + u.1 := by
  change Fintype.card ((s.J ⊕ Fin q.1) ⊕ Fin u.1) = _
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

theorem read_main (v : Resident s) (l : Thin.Choice (Line m))
    (h : Fintype.card (SpaceIndex s l) ≤ 4*width m) :
    OnlineLocal.Charge (nextMain v l) (cost (4*width m)) :=
  extends_ok _ _ _ ((main_size l).symm.le.trans h)

@[macro_inline] def withSide (v : Resident s) (q u : Thin.Choice (Fin p))
    (h : Fintype.card (Second e q u) ≤ width m)
    (k : SideIndex e q u → GF R z c b) :
    GF R z c (b+cost (width m)+1+cost (width m)+1) := by
  have hv : fee v.cols + 2 ≤ 32 := by rw [v.rightFee];decide
  let t := extend v.cols q.1 hv
  have ht : fee t.val + 2 ≤ 32 := by
    dsimp only [t]
    rw [extend_fee,v.rightFee]; decide
  let j := extend t.val u.1 ht
  rw [side_size] at h
  refine GF.charge t (extends_ok _ _ _ (N:=width m) (by omega))
    (GF.charge j (extends_ok _ _ _ ?_) (k j.val))
  rw [Fintype.card_sum,Fintype.card_fin]
  exact h

@[macro_inline] def verify (v : Resident s) (l : Thin.Choice (Line m))
    (h : Fintype.card (SpaceIndex s l) ≤ 4*width m)
    (k : MainIndex s l → Columns (pivot s l) → Function.Injective (pivot s l) → GF R z c b)
    (j : ¬Function.Injective (pivot s l) → GF R z c b) :
    GF R z c (b+4096*(m+1)+cost (4*width m)+1) := by
  let a := nextMain v l
  have h₀ := Pivot.price ((size a.val).le.trans h)
  let E := Sum.elim v.column.value l.2
  have he : E = pivot s l := by
    rw [pivot,←funext v.column.correct]
  exact GF.charge a (read_main v l h)
    ((Pivot.test a.val.numbering.code.symm E he (k a.val) j).mono le_rfl
      (Nat.add_le_add_left h₀ _))

end Handover
end Rank2.UniformForest.Interior
