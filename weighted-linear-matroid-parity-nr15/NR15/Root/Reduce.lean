import NR15.Root.Reassociate

/-! Equality of all future tested supports, including failed tests. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR53.Skew NR53.Wedge Finset Matrix Binary
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {i : J} {k : I} {X : Finset J} {Z : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}

variable {U : Finset I}

open Schur
theorem remove_iff (sub : X ⊆ changes a b) :
    Nonsingular (augmented M) (removed I a X ∪ used o b U) ↔
      Nonsingular (augmented M) (used o b U) := by
  induction X using Finset.induction_on with
  | empty => simp [removed]
  | @insert i X n ih =>
    have ne := mem_changes.mp (sub (mem_insert_self i X))
    have dis : Disjoint ({plug I a i,tip I a i} : Finset (Axis I Y))
        (removed I a X ∪ used o b U) := by
      rw [disjoint_insert_left,disjoint_singleton_left]
      simp [used,n,ne]
    have trim := ((socket M a i).clear dis).union_iff (Subset.refl _)
    rw [show removed I a (insert i X) = {plug I a i,tip I a i} ∪ removed I a X from
      by simp only [removed,biUnion_insert],union_assoc,trim]
    exact ih ((subset_insert _ _).trans sub)

def remaining (M : Matrix (Plain I Y) (Plain I Y) F) (o a : ∀ i, Y i) (U : Finset I) :=
  residual (augmented M) (used o a U)

theorem advance (mon : ∀ i, o i ≠ a i → o i ≠ b i)
    (su : Disjoint U Z) (h : Nonsingular (augmented M) (used o a U)) :
    Nonsingular (remaining M o a U) (next o a b Z) ↔
      Nonsingular (augmented M) (used o b (U ∪ Z)) := by
  have t := (canonical h (disjoint (o:=o) (a:=a) (b:=b) su)).union_iff (Subset.refl _)
  rw [footprint mon,remove_iff inter_subset_right] at t
  exact t.symm

end NR15.Root.Board
