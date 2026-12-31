import NR53.ArchiveBookCost
import NR53.ArchiveSelect
import NR53.SparseUpdateTransfer
import NR53.ArchivePacket
import NR53.UncutThinRead

/-! The size increase and the cost of a boundary scan both depend on the same actual row lengths. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable [DecidableEq F]

/-! The logically reconstructed pile after a sparse step agrees with the full update, down to every saved field and unused slot. -/
section
open Phys.Uncut.SparseUpdate
variable {d₀ : Alarm.Record} {f : Mem F} {p m₀ : Mem ℕ}
variable {z : Mem (Data F)} {g : Pile F}
open EchoCheck Pulse.Journal
variable {b₀ : Motion} {ν : Stream.Stamp} {x : Cabinet F}
open Skew Skew.Hubs Phys.Uncut
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → Wedge.FamilyOut F (Fin n)} {y : Cabinet F}
variable (v : Look R x P) (e : Stream.Represents ν x)
  (c : EchoCheck.closed (climb x) = true)
  (h : Listed n d₀ f) (u₀ : ∀ i < n, f i = factorAt (contact x) i)

/-! The complete sparse spool invariant propagates from one accepted alarm to the next. The initial base piles remain unchanged in the invariant. -/
section
variable {G Z : Mem (Pile F)} {ξ : Reply F}

/-! A possible pop always comes from a complete pile. A working header on a hot axis therefore suffices to run the ordinary installation rule. -/
section
variable {s : Cabinet F} {m₁ m₂ : Mid F} {a₁ a₂ : Marked F} {c₁ c₂ : Bool × Pile F}
  {θ : Bool}

/-! The forward and backward metadata passes on a working snapshot reproduce the exact packet, and preserve the header relation on all old hot axes. -/
section
variable {θ₀ : Mem Bool}

def normal (x s : Cabinet F) := backward (forward s (unplug (contact x)) (elapsed x))

end

/-! The compact cabinet is read through its packet, lengths and last cells. Each whole-array read is a charged loop. -/

end

end

end

/-! One dense pass can create a cell only on a hot axis. Its saved source is the packet of the working snapshot. -/
section
variable {q : Times} {d : Deltas F} {c e : Region}
  {q₀ : Times} {d₀ : Deltas F} {z : Mem (Data F)} {g : Pile F}
variable {a a' : Rows F} {p : Path F} {v : Entry F} {g₀ g' : Pile F}
  {z' : Mem (Data F)} {θ θ' : Bool}
variable {G G' Z Z' G₀ : Mem (Pile F)} {r₀ : Mem Bool}
variable {w : Plan F} {s : Book F} {r₁ : Mem Bool}
open Phys.Uncut EchoCheck Pulse.Journal
variable {x y : Cabinet F} {d₁ : MapData F} {ν : Stream.Stamp}

def undo (c : Bool × Pile F) := if c.1 then Pile.pop c.2 else c.2

def now (x : Cabinet F) := thinData x.1.1.1.1

theorem next_pile (x : Cabinet F) (r : i < x.1.1.1.1.1.1) :
    thinPile ((hopBack x).2 i) =
      undo (install (blocked (now x) (unplug (contact x))) (now x) (unplug (contact x))
        (elapsed x) i (thinPile (x.2 i))) := by
  change (thin (hopBack x)).2 i = _
  rw [← Phys.Uncut.round_exact]
  change tab (blankPile F) x.1.1.1.1.1.1 (popAt (forward (thin x)
    (unplug (contact x)) (elapsed x)).2) i = _
  rw [tab_in _ _ r]
  change undo (tab (false,blankPile F) x.1.1.1.1.1.1 (fun k =>
    install (blocked (now x) (unplug (contact x))) (now x) (unplug (contact x))
      (elapsed x) k (thinPile (x.2 k))) i) = _
  rw [tab_in _ _ r]

end

end NR53.Front.Archive
