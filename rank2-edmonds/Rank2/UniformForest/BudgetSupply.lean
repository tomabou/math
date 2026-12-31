import Rank2.UniformForest.BudgetSlices
import Rank2.OnlineBristle.Projection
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

open OnlineMeter
namespace Budget
variable {e : Departure s} {D : Swing e}

open Meter RowDirectory
variable {H : Draft.Shape e.flight.ledger}
    {I : Type} {x : A K} {h : K → ℕ}

open OnlineFeed
variable {J T : Type}

variable {W : Memory m p}
open Charge


open Contribution

theorem sortedI (s : ℕ) : (⟨s,id⟩ : Stream (Fin s)).Sorted Address.key :=
  ⟨fun _ _ h => h,fun i => ⟨i,rfl⟩⟩

@[macro_inline] def project (v : Layout Y) {q : Bank A (Line k) (Line m)}
    {u : Code A (Forecast.Rows m)} (hu : EC u c a)
    (hq : ∀ i j, EC (q i j) c 0) (hc : a+2 ≤ c) :
    Source (Forecast.project Y.cover q u) c 2 where
  size := k*2
  card := (Stream.plane_sorted (sortedI k)).card
  cell i j := by
    have hs : ((⟨k,id⟩ : Stream (Fin k)).plane ⟨2,id⟩).Sorted Address.key :=
      Stream.plane_sorted (sortedI k)
    exact Eq.mp (congrArg (fun h => EC (Forecast.project Y.cover q u h j) c 2)
      (position hs i).symm)
      (OnlineBristle.projectEC v.physical v.valid hq hu (by omega) (i.divNat,i.modNat) j)

@[macro_inline] def shiftedUnit (A : Wire) (hc : 0 < c) (i j : Line m) :
    EC (Contribution.unit A i j) c 2 :=
  (EC.lit (decide (j = i)) hc).mono le_rfl (by decide)

variable {S : Finset Y.nodes} {u : Code A (Forecast.Rows m)}
    {z : Code A (Mat (Line m) (Line m))}
    {w : Slots.Book m 1}

@[macro_inline] def through (v : Layout Y) (hs : Subfamily Y S w)
    (hz : EC z c b) (hc : b+1 ≤ c) :
    Source (fun i : S => Code.get z (Y.forest.inPivot i.val)) c 2 where
  size := w.count 0
  card := (ordered_paid hs).card
  cell i j := by
    rw [←input_ok v hs]
    exact ((hz.atIdx (input v hs i) hc).atIdx j (by omega)).mono le_rfl (by decide)

@[macro_inline] def owned (v : Layout Y) (hs : Subfamily Y S w)
    (hu : EC u c a) (hc : a+1 ≤ c) :
    Source (fun i : S => look Y u i.val) c 2 where
  size := w.count 0
  card := (ordered_paid hs).card
  cell i j := by
    let o : Ref Y := Ref.point (hs.valid.embedding 0 i) (hs.label i).val (hs.label_root i).symm
    rw [look,position (ordered_paid hs)]
    change EC (if Y.forest.set (hs.label i).val j.1 then _ else _) _ _
    rw [show (hs.label i).val = o.idx from (Ref.idx_point ..).symm,← o.part v.valid]
    change EC (if zone v.physical (hs.valid.embedding 0 i) j.1 then _ else _) c 2
    if h : zone v.physical (hs.valid.embedding 0 i) j.1 then
      rw [ite_eq_left h]
      exact ((hu.atIdx j.1 hc).atIdx j.2 (by omega)).mono le_rfl (by decide)
    else
      rw [ite_eq_right h]
      exact (EC.lit false (by omega)).mono le_rfl (by decide)

end Budget
end Rank2.UniformForest.Interior

