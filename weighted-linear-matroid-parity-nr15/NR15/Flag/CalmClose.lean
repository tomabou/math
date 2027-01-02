import NR15.Flag.CalmOrder
import NR15.Flag.CalmHot
import NR15.Canopy.Next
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


theorem Insert.hot_order
    (v : g.Ready h.N h.H h.a h.b (h.width (i+1)))
    (s : Canopy.Sorted n g.chart)
    (q : Chosen h i (dest) c U)
    (u : loaded (fo) (sc) c (dest).shape U (dest).owner (dest).fees (dest).endFee
      (dest).offer (dest).op tickets)
    (y : Weave.Shadow ((fo).tone n) ((fo).activeTape (sc)) ((fo).tone n) ν) :
    Canopy.Sorted n ν := by
  have ev : (fo).gauge = ReserveSplit.gauge (h.height i+1) := by
    unfold ReserveSplit.gauge
    exact Prod.ext rfl (by change 1 = min (h.height i+1) 1;omega)
  have f₀ := q.freeze
  rw [ev] at f₀
  have e := x.overlay v.ok v.tray.strong f₀
  have p := NR15.Root.Cargo.hot_order (z:=fo) (r₀:=sc) s q u e
  exact p.same y.1 (fun _ h => (y.2 _ h).area)

end NR15.Root.Cargo

