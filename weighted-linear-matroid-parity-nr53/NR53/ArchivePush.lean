import NR53.ArchiveIntervals

/-! Read the live aggregate at constant cost from the old top, the first and last group times, and the last sparse coefficient. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable {d : Deltas F} {q : Times} {g : Pile F} {z : Mem (Data F)} {a : F}

/-! All current computations on a hot axis inspect only its length, height and top. Cold axes retain their full arrays for possible pops. -/
section

structure Header (g h : Pile F) : Prop where
  len : g.1 = h.1
  height : g.2.1 = h.2.1
  last : g.2.2 (g.2.1-1) = h.2.2 (h.2.1-1)

variable {h w : Pile F}

theorem Header.refl (g : Pile F) : Header g g := ⟨rfl,rfl,rfl⟩

theorem Header.base_eq (a : Header g h) : foot g = foot h := by
  refine Prod.ext a.len ?_
  change Pile.prefixAt g g.2.1 = Pile.prefixAt h h.2.1
  unfold Pile.prefixAt
  rw [a.last,a.height]

end

end NR53.Front.Archive
