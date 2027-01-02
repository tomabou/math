import NR15.Flag.ShuttleStep
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
noncomputable section
namespace NR15.Stairs.Lift

open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
open NR15.Root.Solo NR15.Root.Solo.Relaunch NR53.Branched.Rescan.Period
open NR15.Flag NR15.Flag.Macro NR15.Flag.Macro.Migrate NR15.Digit
open NR15.Tenure NR15.Payments NR15.Flag.Lobby

open NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry
open NR15.Root.Carve NR15.Root.Slice
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ} [NeZero n]
  {h : Pitch} {g f u : Part F n} {w : Fin p → ℤ}
  {c : Upper (Fin n)} {U : Finset ℕ}
  {tickets : vertices U → Ticket F n} {ρ : Fin n → Fin n}
  {I : Type} [Fintype I] [DecidableEq I] {q t : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {L : Prices r q} {task : Reprice.Task (Ordinary.Name p S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))}
  {D : I → Act F n} {book : Binder F} {side : EntryData F}
  {deck : Deck F} {E clocks : Mem ℕ} {m₁ : Chart.Marks F} {y : Bunch F}


variable (v : RunAt h (i+1) clocks task A w L O D J S book side j g deck E m₁)
  (x : Scheme I g.z g.shape g.owner (h.height i+1))
local notation "dest" => Insert.patched g (h.height i+1) x

include v

theorem launch (a : Step n h i) (fr : Fresh h.P h.d clocks) :
    ∃ (c : Upper (Fin n)) (U : Finset ℕ) (tickets : vertices U → Ticket F n) (ρ : Fin n → Fin n),
      Launch h i task A w L O D J S book side j 0 (dest) c U tickets ρ := by
  have b := Insert.before x v.work.live a.wide
  have tw := prior v x a
  have d := covered b.ready a.hi (fun q => (tw.usable a.valid fr q).held)
    (fun h₀ => (tw.bare (by omega)).clear b.config.stock)
  obtain ⟨c,U,z⟩ := Stairs.choose b.ready (Insert.far x) d
  obtain ⟨tickets,ρ,u,l⟩ := Chosen.laden z b.ready
  have s : DataAt h i (dest) c U :=
    Insert.split x v.work.live a.wide rfl rfl rfl z
  exact ⟨c,U,tickets,ρ,b,z,s,u,l⟩

end NR15.Stairs.Lift

