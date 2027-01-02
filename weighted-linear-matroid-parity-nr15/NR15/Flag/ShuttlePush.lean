import NR15.Flag.ShuttlePacked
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


theorem pushed
    (v : Crew h (i+1) clocks task A w L J S y m₁)
    (a : Step n h i) (fr : Fresh h.P h.d clocks) (ex : S₀.Nonempty)
    (le : y.2.2 (i+1) ≤ h.H*h.H/4) :
    Ready (job h i n p r y).2.2.2 ∧
    Crew h i clocks task A w L J S (run (job h i n p r y)) m₁ := by
  obtain ⟨I,k₁,k₂,k,O,D,book,side,j,g,eq,v₀⟩ := v
  have ey : y = bunch g book side y.2.1 y.2.2 := Prod.ext eq rfl
  rw [ey]
  obtain ⟨x⟩ := scheme v₀ a.valid fr
  obtain ⟨c,U,tickets,ρ,b⟩ := launch v₀ x a fr
  obtain ⟨op,f,u,s,z⟩ := b.materialize a.hi a.ht a.limit ex
  exact ⟨ready x v₀.work.live.ready a.wide a.pos a.mono op,packed v₀ x b a fr le s z⟩

@[simp] theorem run_age : (run (job h i n p r y)).2.2 = Stack.push y.2.2 i := rfl

end NR15.Stairs.Lift

