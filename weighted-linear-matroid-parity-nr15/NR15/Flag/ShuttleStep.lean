import NR15.Split.Kept
import NR15.Split.Peel
import NR15.Stairs.Patch
import NR15.Stairs.Guided
import NR15.Split.Loaded
import NR15.Flag.VirtualSplit
import NR15.Flag.CalmClose
import NR15.Flag.LookNarrow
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


/-- All numerical requirements for descending a level, independent of
the semantic data stored in the decks. -/
structure Step (n : ℕ) (h : Pitch) (i : ℕ) : Prop where
  valid : h.Valid
  hi : i ≤ h.d
  limit : Tilt.Limit n h.N h.H h.a h.b (h.width i)
  sz : h.rows ≤ n
  wide : 10*n ≤ h.N
  ht : h.height i ≤ h.width i*h.width i
  pos : 1 ≤ h.width i
  mono : h.width i ≤ h.width (i+1)


variable (v : RunAt h (i+1) clocks task A w L O D J S book side j g deck E m₁)
  (x : Scheme I g.z g.shape g.owner (h.height i+1))
local notation "dest" => Insert.patched g (h.height i+1) x

include v in
theorem scheme (valid : h.Valid) (fr : Fresh h.P h.d clocks) :
    Nonempty (Scheme I g.z g.shape g.owner (h.height i+1)) := by
  have a := v.work.live
  have m := v.work.chain.space valid fr (Stowed.ready a.ready) a.config.stock
  exact Scheme.possible a.ready.ok a.config.stock.2.1 m le_rfl

include v in
theorem tag : Tag task A J S O D (dest) m₁ := by
  refine ⟨?_,v.tag.saved⟩
  intro l q
  exact v.tag.face l (by rw [← x.shade];exact q)

include v in
theorem inner : Masked h (i+1) task J (dest) deck :=
  v.inner.keep x.shade (fun _ _ => Iff.rfl)

include v in
theorem prior (a : Step n h i) :
    Tower h deck clocks E (i+1) 0 O (dest) := by
  have q := v.work.live.ready
  have p : Travel h (Equiv.refl _) g (dest) (h.height i+1) 0 :=
    x.passage h.N h.H h.a q.ok q.tray.strong
  exact v.work.chain.patch p (by have := a.valid.next i; omega)

end NR15.Stairs.Lift

