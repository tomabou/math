import NR53.ArchivePrepareCost
import NR53.ArchiveSlotCost

/-! The copy budget is computed from the active heights in the initial piles and the observed sizes of the files and per-axis paths. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable [DecidableEq F]
variable {q : Times} {d : Deltas F} {c e : Region}
  {q₀ : Times} {d₀ : Deltas F} {z : Mem (Data F)} {g : Pile F}
variable {a a' : Rows F} {p : Path F} {v : Entry F} {g₀ g' : Pile F}
  {z' : Mem (Data F)} {θ θ' : Bool}
variable {G G' Z Z' G₀ : Mem (Pile F)} {r₀ : Mem Bool}
variable {w : Plan F} {s : Book F} {r₁ : Mem Bool}
open Phys.Uncut
variable {x y : Cabinet F}
variable {b : Bases F} {l₀ : Paths F} {y₀ : Board F}

abbrev TableArg (F : Type) := (ℕ × ℕ) × (Book F × Mem (Data F)) × Mem (Pile F) × Mem (Pile F)

/-! The delayed reader first computes a scalar slot, then selects exactly one opaque source. The same reserve covers all depths and out-of-range indices. -/
theorem make_load (x : I → Slot F) (r : I → Mem (Data F)) {m : I → ℕ} (h : ∀ i, 1 ≤ m i) :
    Makes F r x (fun i => load (r i) (x i)) m := by
  have u := Fixed.var (F:=F) (X:=Slot F)
  have w := Makes.ref (u.snd.snd.snd.fst.paid x (Budget.of_nat h)) r h
  exact (Makes.fixed u.fst x r h).pair ((Makes.fixed u.snd.fst x r h).pair
    ((Makes.fixed u.snd.snd.fst x r h).pair (w.pair (Makes.fixed u.snd.snd.snd.snd x r h))))

/-! An actual delayed table realizes the complete logical array, with a computed worst-case logarithmic reserve for subsequent reads. -/
def Safe (x : TableArg F) (r : Mem Bool) (G : Mem (Pile F)) :=
  Catalogue x.1.1 x.2.1.2 x.1.2 r x.2.1.1 x.2.2.1 G ∧
  Clean x.1.1 x.2.2.1 ∧ Unused x.1.1 G ∧ ∀ i < x.1.1, Header (x.2.2.2 i) (G i)

end NR53.Front.Archive
