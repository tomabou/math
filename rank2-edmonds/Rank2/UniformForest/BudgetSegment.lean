import Rank2.UniformForest.BudgetSource
import Rank2.UniformForest.Movement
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

structure Segment (V : Fin m → Prop) where
  road : Road m
  member : ∀ i, road.table.owners.get i = some road.bucket ↔ V i

namespace Segment
variable {V : Fin m → Prop}

@[macro_inline] def read (f : Support m) (hf : ∀ i, f i = true ↔ V i) :
    Run (Segment V) :=
  let v := Movement.build f
  ⟨⟨v.val,fun i => ((Movement.built f).val i).trans (hf i)⟩,v.work,v.peak⟩

theorem read_ok (f : Support m) (hf : ∀ i, f i = true ↔ V i) :
    OnlineLocal.Charge (read f hf) (Catalog.charge m) :=
  ⟨(Movement.built f).work,Nat.eq_zero_of_le_zero (Movement.built f).peak⟩

@[macro_inline] def tag (u : Segment V) (j : Fin u.road.size) : Subtype V :=
  ⟨u.road.point j,(u.member _).mp (u.road.valid.belongs u.road.bucket j).1⟩

noncomputable abbrev items (u : Segment V) : Stream (Subtype V) := ⟨_,u.tag⟩

theorem sorted (u : Segment V) : u.items.Sorted Address.key := by
  refine ⟨fun _ _ h => u.road.valid.increasing u.road.bucket h, ?_⟩
  intro i
  obtain ⟨j,hj⟩ := u.road.valid.occurrence u.road.bucket ((u.member i.val).mpr i.property)
  exact ⟨j,Subtype.ext hj⟩

variable [DecidablePred V]

@[macro_inline] def bank (u : Segment V) {b : Bank A (Subtype V × Fin 2) T}
    (cells : ∀ i j l, EC (b (u.tag i,j) l) c a) :
    Source b c a where
  size := u.road.size*2
  card := (Stream.plane_sorted u.sorted).card
  cell i j := by
    have hs : (u.items.plane (⟨2,id⟩ : Stream (Fin 2))).Sorted Address.key :=
      Stream.plane_sorted u.sorted
    exact Eq.mp (congrArg (fun h => EC (b h j) c a) (position hs i).symm)
      (cells i.divNat i.modNat j)

end Segment

end Budget
end Rank2.UniformForest.Interior
