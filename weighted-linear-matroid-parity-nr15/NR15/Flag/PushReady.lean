import NR15.Flag.PushPaid
import NR15.Flag.VirtualPurpose
import NR15.Stairs.Choice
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

def start (h : Pitch) (i n p r d : ℕ) (f : Live F) : Input F :=
  input n p r d h.N h.H h.a h.b (h.width (i+1)) (h.width i)
    (h.N * (h.far i)) (h.N * (h.near i)) (h.height i) f

def packet (h : Pitch) (i : ℕ) (g : Part F n) : Lens.Request F :=
  ((h.N,h.H,h.a,h.b,h.width (i+1),h.width i),
    (focus h i g.z,scale h i),g.actual)

theorem prepare (x : Scheme I old.z old.shape old.owner (h.height i + 1)) :
    request (start h i n p r d (liveAt old log side)) =
      packet h i (Insert.patched old (h.height i+1) x) := rfl

theorem rows_bound (v : Part.Prepared g h.N h.H h.a h.b (h.width (i+1))) :
    Compact.Size g.lit n + g.cuts.1 + 1 ≤ h.H*h.H := by
  rw [NR15.Root.Rank.size_lights,v.tray.tint]
  unfold NR15.Root.Rank.lights
  have a := v.tray.rows
  have b := v.tray.run
  omega

theorem ready (x : Scheme I old.z old.shape old.owner (h.height i + 1))
    (v : old.Ready h.N h.H h.a h.b (h.width (i+1))) (w : 10*n ≤ h.N)
    (hm : 1 ≤ h.width i) (hm₁ : h.width i ≤ h.width (i+1))
    (o : Lens.Request.Open (packet h i (Insert.patched old (h.height i+1) x))) :
    Ready (start h i n p r d (liveAt old log side)) := by
  have y := Insert.prepared x v w
  have u := v.tray.permit
  let g := Insert.patched old (h.height i + 1) x
  refine ⟨⟨Insert.can x v,o⟩,⟨u.highPos,u.room,u.active⟩,hm,hm₁,?_,?_,y.tray.count⟩
  · exact y.ok.width.trans_le u.cols
  change Compact.Size g.lit g.z.width + g.cuts.1 + 1 ≤ h.H*h.H
  rw [show g.z.width = n from y.ok.width]
  exact rows_bound y

end NR15.Stairs.Lift

