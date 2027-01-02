import NR15.Root.MdReturned
import NR15.Root.MdCycleFee
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Branched NR53.Phys NR53.Repair NR53.Wedge
open Spin Spin.Deferred Spin.Deferred.Nested NR53.Wedge.Spin.Deferred.Ledger
open NR15.Root.Mid NR15.Root.Pivot NR15.Run
open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Deferred.Nested.Cycle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {n d N H a b M j k : ℕ}
abbrev Slots := Mem ℕ × Mem ℕ

abbrev Shipment (F : Type) :=
  (ℕ × ℕ × Pivot.Card F) × Mem Bool × Slots × Binder F × Side F

namespace Shipment
variable (x : Shipment F)
abbrev n₀ := x.1.1
abbrev d₀ := x.1.2.1
abbrev tape := x.1.2.2
abbrev limits := x.tape.2
abbrev view := x.tape.1
abbrev N₀ := x.limits.1
abbrev H₀ := x.limits.2.1
abbrev lo := x.limits.2.2.1
abbrev hi := x.limits.2.2.2.1
abbrev M₀ := x.limits.2.2.2.2
abbrev old := x.2.1
abbrev coord := x.2.2.1
abbrev log := x.2.2.2.1
abbrev marks := x.2.2.2.2
def order := thaw x.n₀ x.old x.view.1.cut x.coord.1 x.coord.2
def frame := unroll x.n₀ x.d₀ x.N₀ x.H₀ x.lo x.hi x.M₀ x.old x.coord.1 x.coord.2 x.view
def trail : Nested.Cycle.Receipt F := (x.n₀,x.order.1,x.order.2,x.log)
def data := (settle x.frame x.log,x.frame.carry x.marks,x.order,
  compose x.n₀ x.coord.1 x.coord.2 x.order.1 x.order.2)

structure Charge (x : Shipment F) (δ t : ℝ) : Prop where
  filed : Filed x.view x.N₀ x.H₀ x.lo x.hi x.M₀
  tax : Pivot.budget δ x.N₀ x.H₀ x.M₀ ≤ t
  width : (x.n₀ : ℝ) ≤ t
  shape : Fits x.frame x.N₀ x.H₀
  grant : NR15.Flag.Macro.Migrate.cost x.N₀ x.H₀ ≤ t
  rows : x.marks.1 ≤ x.N₀
  log : Nested.Cycle.Cost (Nested.Cycle.Receipt.core x.trail) t

end Shipment

theorem paid_compose (s : ι → ℕ) (l w m n : ι → Mem ℕ) (h : Budget T)
    (v : ∀ i, (s i : ℝ) ≤ T i) :
    Paid F (fun i => (s i,l i,w i,m i,n i))
      (fun i => compose (s i) (l i) (w i) (m i) (n i)) T := by
  let X := ℕ × Mem ℕ × Mem ℕ × Mem ℕ × Mem ℕ
  have a : Fixed F (fun x : X => x.1) := by circuit
  let input := fun i => (s i,l i,w i,m i,n i)
  have u := a.payTab (.num 0) (show Fixed F (fun x : X × ℕ =>
    x.1.2.1 (x.1.2.2.2.1 x.2)) by circuit) input h v
  have r := a.payTab (.num 0) (show Fixed F (fun x : X × ℕ =>
    x.1.2.2.2.2 (x.1.2.2.1 x.2)) by circuit) input h v
  exact u.pair r

end NR15.Root.Cargo
