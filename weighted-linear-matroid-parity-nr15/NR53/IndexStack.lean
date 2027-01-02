import NR53.TrustVisit
import NR53.TrustRows
import NR53.RegistryTop

/-! The last live pointer of each axis is indexed by its own actual pile depth. Write tentative replacements only in the first unoccupied cell. Reading a lower cell after a pop needs no restoration scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Matrix Skew Skew.Hubs Wedge Wedge.Recover Front Phys
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p : ℕ} {x y : Cabinet F}
  {M : Finset (Fin n)} {s π : Fin n → ℤ} {i j : Fin n} {h : ℕ} {X : Set (Fin n)}
  {A : Tagged F (Fin n) (Fin p)}
  {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n} {k : H}
  {Q : H → Tagged F (Fin n) (Fin p)} {α : Fin n → Fin p → Prop}
  {I : Type*} {T : I → ℝ}

abbrev IndexStack (F : Type) := ℕ × Mem (Mem Slot) × Recovery.Book F

namespace IndexStack
open JourneyData

def active (d : IndexStack F) (x : Cabinet F) : Ledger F :=
  (d.1,tab vacantSlot x.1.1.1.1.1.1 (fun i => d.2.1 i (x.2 i).2.1),d.2.2)

def composeAt (d : IndexStack F) (x : Cabinet F) :=
  JourneyData.compose (singleVisit x) (active d x)

def write (d : IndexStack F) (x : Cabinet F) (l : Ledger F) : IndexStack F :=
  (l.1,tab (fun _ => vacantSlot) x.1.1.1.1.1.1 (fun i =>
    store (d.2.1 i) ((x.2 i).2.1+1) (l.2.1 i)),l.2.2)

def record (d : IndexStack F) (x : Cabinet F) :=
  write d x (composeAt d x).result

def used (d : IndexStack F) := {j | 0 < j ∧ j < d.1}

def node (M : Finset (Fin n)) (i : Fin n) (X : Set (Fin n)) : Sample (Fin n) :=
  (univ.filter (fun j => j ∈ X),side M i)

def wide (i : Fin n) (X : Set (Fin n)) :=
  ∃ j k, j ∈ X ∧ k ∈ X ∧ j ≠ i ∧ k ≠ i ∧ j ≠ k

def memory (d : IndexStack F) (M : Finset (Fin n)) (s : Fin n → ℤ) : Inventory F (Fin p) n :=
  fun π j h X A =>
    ∃ Y : Finset (Sample (Fin n)), Sample.Past M (node M j X) Y ∧
    (node M j X ∈ Y ↔ wide j X) ∧
    ∀ {E : Finset (Sample (Fin n))} (q : Model M E), Sample.Inside M E (node M j X) Y →
      Entry q (node M j X) Y A j π s (d.2.1 j.val h) d.2.2 (used d)

theorem node_eq : node M (R.hub k) {i | R.ofAxis i = k} = Packing.point R (side M) k := by
  apply Prod.ext _ rfl
  ext i
  exact (mem_filter.trans (and_iff_right (mem_univ i))).trans point_mem.symm

theorem wide_eq : wide (R.hub k) {i | R.ofAxis i = k} ↔ R.Broad k :=
  ⟨fun e => ⟨e⟩,Broad.two⟩

end IndexStack

end NR53.Packing
