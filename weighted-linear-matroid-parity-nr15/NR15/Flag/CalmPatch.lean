import NR15.Flag.CalmEmbed
import NR15.Flag.VirtualPurpose
import NR15.Root.MdStowed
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


open ReserveSplit ReserveSplit.Registry
variable [NeZero n] {I : Type} [Fintype I] [DecidableEq I] {g : Part F n}

theorem Insert.light_order (x : Scheme I g.z g.shape g.owner t)
    (v : g.Ready N H a b M) (w : 10*n ≤ N) (s : Canopy.Sorted n g.chart) :
    LightOrder n (Insert.patched g _ x).chart g.lit N H a := by
  have p := x.pass
  have d := x.names.directory.inj
  have ok := (Insert.prepared x v w).ok
  have o := Stowed.ready v
  apply LightOrder.embed (f:=(routes g.z t).2.1) s
  · exact fun _ _ y z => p.order y z.le
  · intro i h
    rw [p.top_entry h.le]
    exact p.old_area h
  · intro k b y
    rcases p.complete d b with e|⟨j,h,rfl⟩
    · exact e
    exfalso
    apply y
    have b : Old.area n (Insert.patched g t x).chart ((routes g.z t).2.2 j.val) =
        (x.parts (x.relabel j)).zone := by
      ext i
      change ((tape (routes g.z t) g.z).2.1.2 ((routes g.z t).2.2 j.val)).2.2.2.2 i.val = true ↔ _
      rw [p.branch]
      have eq := (p.added d ((p.token j).mp h)).2
      have a := congrArg (fun z => z.1.2.2.2.2 i.val) eq
      rw [show ((tape (routes g.z t) g.z).2.1.2 _).2.2.2.2 i.val = _ from a]
      exact p.valid.area_iff _ _
    unfold heavy
    rw [b]
    exact o.deep (x.names.hit _)
  intro i l
  obtain ⟨j,_,u⟩ := ok.tape.taped.span.active i (Nat.zero_le _) (by rw [zero_add,← ok.length];exact l)
  exact ⟨j,u⟩

end NR15.Root.Cargo

