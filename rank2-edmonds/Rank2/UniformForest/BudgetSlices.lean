import Rank2.UniformForest.BudgetLevel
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

structure Slice (Y : Memory m p) (S : Finset Y.nodes) where
  entries : Slots.Book m 1
  valid : Subfamily Y S entries

namespace Slice

variable {S : Finset Y.nodes}

@[macro_inline] def sample (x : Layout Y) (v : Flags Y S) (i : Fin m) :=
  Run.step (both (x.occupied i) (v.contains i)) 256

theorem sample_ok (x : Layout Y) (v : Flags Y S) (i : Fin m) :
    Post (sample x v i) 256 0
      (fun b => b = true ↔ ∃ j ∈ S, atRoot Y j = i) := by
  refine ⟨?_,le_rfl,le_rfl⟩
  simp only [sample,Run.step,both,Bool.and_eq_true]
  rw [x.occupied_iff i]
  constructor
  · rintro ⟨⟨j,rfl⟩,h⟩
    exact ⟨j,(v.valid j).mp h,rfl⟩
  rintro ⟨j,h,rfl⟩
  exact ⟨⟨j,rfl⟩,(v.valid j).mpr h⟩

@[macro_inline] def compute (x : Layout Y) (v : Flags Y S) : Slice Y S :=
  ⟨_,(Subfamily.built (sample_ok x v)).val⟩
end Slice

structure TransferSet (D : Swing e) where
  added : Segment (Entered s.Y D.Z)
  lifted : Segment (Higher s.Y D.Z)
  earlier : Payment D.H
  old : Slice s.Y (queued D)
  new : Slice D.Z (unpaired D)

@[macro_inline] def outgoing (x : Layout s.Y) (v : Layout D.Z)
    (ch : Flags s.Y e.flight.changes) (f : Scan.Frames m)
    (hd : Decoded D.H.draft f) (u : Payment D.H) :
    TransferSet D :=
  let q := interrupted x v ch f hd
  ⟨(Segment.read _ (memberNew x v)).val,(raised x v).val,u,
    Slice.compute x q,Slice.compute v (outskirts x q)⟩

abbrev tally (m : ℕ) := Catalog.charge m + (fillW m (reading m) + Catalog.charge m)
  + 2*Subfamily.buildW m 256 + 256

@[macro_inline] def build (x : Layout s.Y) (v : Layout D.Z)
    (ch : Flags s.Y e.flight.changes) (f : Scan.Frames m)
    (hd : Decoded D.H.draft f) (u : Payment D.H) :
    UniformForest.Marks (A:=A) (RowDirectory.build D)
      (fun _ : TransferSet D => required D) c (tally m) where
  run _ _ := Run.step (outgoing x v ch f hd u) (tally m)
  ok := by
    intro K _ _ N h y z hy
    obtain ⟨w,ht⟩ := directories h y D
    have := rate_large (N+w)
    exact ⟨w,ht,(Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by omega))⟩
  same _ _ _ := ⟨rfl,rfl⟩

end Budget
end Rank2.UniformForest.Interior
