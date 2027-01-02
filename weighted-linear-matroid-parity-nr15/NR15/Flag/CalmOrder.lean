import NR15.Flag.CalmRetain
import NR15.Flag.CalmPatch
import NR15.Stairs.Choice
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Nested.Cut NR53.Wedge.Spin.Deferred.Ledger
open NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15 NR15.Root NR15.Root.Cargo NR15.Root.Mid NR15.Root.Slice
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n p r d N H a b M m t B v x : ℕ}
  {μ ν : Replace.Packet F} {lit : Mem Bool} {f : ℕ → ℕ}


open NR15.Stairs Lens ReserveSplit.Registry
variable [NeZero n] {I : Type} [Fintype I] [DecidableEq I] {g cold : Part F n}
  {i : ℕ} {h : Pitch} {U : Finset ℕ} {c : Upper (Fin n)}
  {tickets : vertices U → Ticket F n}
variable (x : Scheme I g.z g.shape g.owner (h.height i + 1))

local notation "dest" => Insert.patched g (h.height i+1) x
local notation "fo" => focus h i (Part.z (dest))
local notation "sc" => scale h i

theorem Insert.cold_order
    (v : g.Ready h.N h.H h.a h.b (h.width (i+1))) (w : 10*n ≤ h.N)
    (s : Canopy.Sorted n g.chart)
    (q : Chosen h i (dest) c U)
    (u : loaded (fo) (sc) c (dest).shape U (dest).owner (dest).fees (dest).endFee
      (dest).offer (dest).op tickets)
    (e : cold.chart = (fo).coldTape (sc)) (b : cold.lit = (fo).bits) :
    LightOrder n cold.chart cold.lit h.N h.H h.a := by
  rw [e,b]
  exact LightOrder.retain (z:=fo) (r₀:=sc) (Insert.light_order x v w s) q u

end NR15.Root.Cargo

