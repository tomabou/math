import FastLDMI.Window.Tiles.Write

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Tiles
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

open Recode Cells
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {v : Axis V} {k n N κ d r : ℕ} {e : Fin k → V} {g : V → Fin k}
  {b : Axis (Fin k)} {a : V ≃ Fin n} {C D : Finset V} {i j : V}
  {P : Arbor.Input V K} {x y z : Store V K}
  {B L : Matrix V V K} {A : Matrix (Fin k) (Fin k) K}
  {c : Session.Capsule (Fin k) K}

variable {h : 0 < k} {M : Buffer k K} {f : V → K} {l : List (Fin k)}

variable {Y : Matrix V V K}

def high (a : V ≃ Fin n) (h : 0 < k) (M : Buffer k K) (g : V → Fin k)
    (C : Finset V) (Y : Matrix V V K) (i j : V) : Result K :=
  ⟨if j ∈ C then Y i j else - read a h M j (g i),
    steps [
      .read,.read,.jump,.read,.read,.read,.read,.read,.read,.mul,
      .read,.read,.mul,.read,.read,.read,.read,.read,.jump,.read,
      .read,.read,.read,.add,.read,.read,.read,.write,.write,.write]⟩

def row (v : Axis V) (b : Axis (Fin k)) (a : V ≃ Fin n) (h : 0 < k)
    (M : Buffer k K) (e : Fin k → V) (g : V → Fin k)
    (C : Finset V) (B Y : Matrix V V K) (i : V) : Result (V → K) :=
  let p := if i ∈ C then tab v (high a h M g C Y i) else write a h M e i (B i) b.indices
  ⟨p.value,p.cost+steps [.read,.read,.read,.jump,.read,.read,.read,.read,.read,.write]⟩

def merge (v : Axis V) (b : Axis (Fin k)) (a : V ≃ Fin n) (h : 0 < k)
    (M : Buffer k K) (e : Fin k → V) (g : V → Fin k)
    (C : Finset V) (B Y : Matrix V V K) : Result (Matrix V V K) :=
  tab v (row v b a h M e g C B Y)

theorem merge_in (u : i ∈ C) :
    (merge v b a h M e g C B Y).value i j =
      if j ∈ C then Y i j else - read a h M j (g i) := by
  unfold merge
  change (row v b a h M e g C B Y i).value j = _
  rw [row,if_pos u]
  rfl

theorem merge_out (q : Zone (· ∈ C) e g) (t : i ∉ C) :
    (merge v b a h M e g C B Y).value i j =
      if j ∈ C then read a h M i (g j) else B i j := by
  change (row v b a h M e g C B Y i).value j = _
  rw [row,if_neg t]
  dsimp only
  split
  next u =>
    exact (congrArg (write a h M e i (B i) b.indices).value (q.back _ u).symm).trans
      (write_here _ _ _ _ _ _ _ q.inj (b.contains _))
  next u =>
    exact write_there (j:=j) a h M e i (B i) (fun r y => u (by rw [y]; exact q.mem r)) _

theorem merge_mixed (q : Zone (· ∈ C) e g) (s : Correct a h M g C B L)
    (w : Alt B) (t : ¬(i ∈ C ↔ j ∈ C)) :
    (merge v b a h M e g C B Y).value i j = Table.inBasis L B i j := by
  by_cases l : i ∈ C
  · have u : j ∉ C := fun z => t (iff_of_true l z)
    rw [merge_in l,if_neg u,s _ _ u l,←(Table.inBasis_alt w L).skew]
  have u : j ∈ C := by by_contra z;exact t (iff_of_false l z)
  rw [merge_out q l,if_pos u,s _ _ l u]

end Tiles

end
end FastLDMI.Gliding
