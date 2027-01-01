import FastLDMI.Blocking.Pipe.Scalar.LocalScan

/-! Runtime environment of a single driver. Gated reads access only the current stock. Serial and stamp tables carry their own clipping rule, so speculative traffic has no out-of-range address. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {S L U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

structure Zone (I X K : Type) [LinearOrder I] [LinearOrder X] [Field K] where
  plan : Machine I X
  live : Finset I
  sources : Finset I
  stock : Finset I
  matrix : I → I → K
  backend : Backend matrix
  flag : Bool
  ports : Ports X
  stamp : ℕ → X
  boundedSerial : ∀ i ≥ plan.slot.axis.len, ports.serial i = ports.serial plan.slot.axis.len
  boundedStamp : ∀ i ≥ plan.slot.axis.len, stamp i = stamp plan.slot.axis.len

namespace Zone
variable (w : Zone I X K)
abbrev dia := w.plan.row.axis
abbrev dex := w.plan.slot.axis
abbrev T := w.live \ w.sources
abbrev H := w.plan.H
abbrev active := w.T.image w.plan.ord
abbrev publicNames := (w.T \ w.H).image w.plan.ord
def size := w.dia.len + w.dex.len + w.backend.work + 1
def paid := restricted w.stock w.matrix
def diag := block w.H w.matrix

theorem positive : 0 < w.size := Nat.zero_lt_succ _
theorem row_bound : w.dia.len+1 ≤ w.size := by unfold size;omega
theorem slot_bound : w.dex.len+1 ≤ w.size := by unfold size;omega
theorem clipped_serial (i : ℕ) :
    w.ports.serial (min i w.dex.len) = w.ports.serial i := by
  rcases le_total i w.dex.len with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h];exact (w.boundedSerial i h).symm

theorem clipped_stamp (i : ℕ) :
    w.stamp (min i w.dex.len) = w.stamp i := by
  rcases le_total i w.dex.len with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h];exact (w.boundedStamp i h).symm

end Zone

/-- Fixed structural accessors. Tuple fields are pointer or scalar slots.
The ordinary inverse key table, live masks and constant rows are materialized
during initialization. Reading a full ordinary row tests its stock bit first. -/
inductive View (w : Zone I X K) : {D E : Type} → ℕ → (D → E) → Type 1 where
  | row {D} : View w 1 (fun _ : D => w.plan.row.key)
  | slot {D} : View w 1 (fun _ : D => w.plan.slot.key)
  | ids {D} : View w 1 (fun _ : D => w.plan.ord)
  | base {D} : View w 1 (fun _ : D => w.plan.base)
  | suffix {D} : View w 1 (fun _ : D => w.H)
  | ordinary {D} : View w 1 (fun _ : D => w.T)
  | live {D} : View w 1 (fun _ : D => w.live)
  | sources {D} : View w 1 (fun _ : D => w.sources)
  | publicNames {D} : View w 1 (fun _ : D => w.publicNames)
  | copies {D} : View w 1 (fun _ : D => w.ports.copyTag)
  | stamp : View w (1+1+1+1) (fun i : ℕ => w.stamp (min i w.dex.len))
  | serial : View w (1+1+1+1) (fun i : ℕ => w.ports.serial (min i w.dex.len))
  | inverse {D} : View w 1 (fun _ : D => frozen w.plan)
  | receipts {D} : View w 1 (fun _ : D => invoice w.plan w.T)
  | stock {D} : View w 1 (fun _ : D => w.stock)
  | mode {D} : View w 1 (fun _ : D => w.flag)
  | zeroBits {D} : View w 1 (fun _ : D => (∅ : Finset I))
  | zeroRow {D} : View w 1 (fun _ : D => (0 : I → K))
  | gated : View w (1+1+1+1) w.paid
  | ordinal : View w (1+1+1+1+1+1+1)
      (fun x : I × I => decide (w.plan.row.key x.2 < w.plan.row.key x.1))
  | head {B} : View w (1+1+1+1) (fun x : List B × B => x.1.headD x.2)
  | tail {B} : View w (1+1) (@List.tail B)
  | store {B} : View w (1+1+1+1+1) (fun x : B × List B => x.1::x.2)
  | nil {D E} : View w 1 (fun _ : D => ([] : List E))
  | prev : View w (1+1) (fun x : ℕ => x-1)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
