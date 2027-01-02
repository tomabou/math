import NR15.Stairs.Patch
import NR15.Stairs.Log
import NR15.Flag.StackPool
import NR15.Root.MdFrame
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ} [NeZero n]
  {h : Pitch} {g f u : Part F n} {w : Fin p → ℤ}
  {N H a b M : ℕ} {c : Upper (Fin n)} {U : Finset ℕ}
  {tickets : vertices U → Ticket F n}
  {ρ : Fin n → Fin n} {π : Fin n → ℤ}


open NR15.Root.Solo NR53.Branched.Rescan.Period NR15.Flag.Macro NR15.Flag.Macro.Migrate
variable {I : Type} [Fintype I] [DecidableEq I] {q t : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {L : Prices r q} {task : Reprice.Task (Ordinary.Name p S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))}
  {D : I → Act F n} {book : Binder F} {side : EntryData F}


open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {E clocks : Mem ℕ} {deck : Deck F}

abbrev Bunch (F : Type) := Live F × Deck F × Mem ℕ

def bunch (g : Part F n) (book : Binder F) (side : EntryData F) (deck : Deck F)
    (E : Mem ℕ) : Bunch F := (liveAt g book side,deck,E)

/-- Working level with all its older suspended levels. The level number and
the day counters are external. -/
structure Working (h : Pitch) (i : ℕ) (clocks : Mem ℕ) (task : Reprice.Task (Ordinary.Name p S₀) n)
    (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r q)
    (O : Parent F I n k (mates (Branched.layout task))) (D : I → Act F n)
    (J : Selection p) (S : Selection r) (book : Binder F) (side : EntryData F)
    (j : ℕ) (g : Part F n) (deck : Deck F) (E : Mem ℕ) : Prop where
  live : Frame task A w L O D J S book side j h.rows h.N h.H h.a h.b (h.width i) 0 g
  chain : Tower h deck clocks E i 0 O g
  safe : LogSafe h (E i) D j

/-- Hiding the split-dependent index type, parent, and those descriptions of
a part that have no operational representation. -/
def Staff (h : Pitch) (i : ℕ) (clocks : Mem ℕ) (task : Reprice.Task (Ordinary.Name p S₀) n)
    (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r q)
    (J : Selection p) (S : Selection r) (y : Bunch F) :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (k : ℕ)
    (O : Parent F I n k (mates (Branched.layout task))) (D : I → Act F n)
    (book : Binder F) (side : EntryData F) (j : ℕ) (g : Part F n),
    y.1 = liveAt g book side ∧ Working h i clocks task A w L O D J S book side j g y.2.1 y.2.2

theorem Working.staff (x : Working h i clocks task A w L O D J S book side j g deck E) :
    Staff h i clocks task A w L J S (bunch g book side deck E) :=
  ⟨I,inferInstance,inferInstance,k,O,D,book,side,j,g,rfl,x⟩

theorem Working.usable (x : Working h i clocks task A w L O D J S book side j g deck E)
    (y : h.Valid) (fr : Fresh h.P h.d clocks) (hi : i ≤ h.d) : Usable h clocks i g :=
  x.chain.usable y fr hi

theorem Working.limit (x : Working h i clocks task A w L O D J S book side j g deck E)
    (y : E i ≤ h.H*h.H/4) : j ≤ h.H*h.H := by
  have := x.safe.1
  omega


end NR15.Stairs
