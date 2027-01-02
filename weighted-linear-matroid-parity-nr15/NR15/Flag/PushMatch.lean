import NR15.Flag.PushReady
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
noncomputable section
namespace NR15.Stairs.Lift
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Nested.Cut NR53.Wedge.Spin.Deferred.Ledger
open NR15 NR15.Root NR15.Root.Cargo NR15.Root.Mid NR15.Flag.StaticCost
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express.Ledger (L rich logarithm)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {Λ : ι → ℝ} {δ : ℝ}
    {n p r d N H a b M m t B v x : ℕ}


open NR15.Flag.Macro.Migrate NR15.Root.Pivot
open NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry
variable [NeZero n] {I : Type} [Fintype I] [DecidableEq I] {h : Pitch} {i : ℕ}
    {g old cold : Part F n} {log : Binder F} {side : EntryData F}

open Lens
local notation "fo" => focus h i g.z
local notation "sc" => scale h i
local notation "cl" => coldJob n (fo) (sc) g.z g.cuts g.index
local notation "ch" => hotJob n (fo) (sc) g.z g.cuts g.index
local notation "part₀" => Lens.dressAt (fo) (sc) g.z

theorem exposed (v : Part.Prepared g h.N h.H h.a h.b (h.width (i+1))) :
    Lens.Request.data (packet h i g) =
      ((archive n (fo) (sc) g.z g.cuts g.index g.grid,
        showcase n h.N h.H h.a h.b (h.width (i+1)) (fo) (sc) g.z g.cuts g.index g.grid),
        Binder.initial (part₀).2.2 F,(fo).cover (sc),(part₀).2.1.2.2.1,g.z.cut) := by
  unfold Lens.Request.data
  rw [show Lens.Request.n (packet h i g) = n from v.ok.width]
  rfl

theorem available (v : Part.Prepared g h.N h.H h.a h.b (h.width (i+1)))
    (p : Tilt.Enabled (cl) h.N h.H h.b (h.width (i+1)))
    (q : Tilt.Enabled (ch) h.N h.H h.b (h.width i))
    (s : Shell.Permit n h.N h.H h.a (h.b+1) (h.width (i+1)) ((fo).coldTape (sc))
        (report (cl)).2.1 (report (cl)).2.2 (fo).bits) :
    Lens.Request.Open (packet h i g) := by
  have tw : (packet h i g).2.n = n := v.ok.width
  have r : (packet h i g).2.cold = (cl) := by unfold Lens.Parcel.cold; rw [tw]; rfl
  have t : (packet h i g).2.hot = (ch) := by unfold Lens.Parcel.hot; rw [tw]; rfl
  constructor
  · rw [r];exact p
  · rw [t];exact q
  unfold Lens.Request.n Lens.Request.left
  rw [r,tw]
  exact ⟨inferInstance,s⟩

end NR15.Stairs.Lift

