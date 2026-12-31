import NR53.TierDistance
import NR53.Prefix

/-! W8. An actual change in each small participating component suffices. The sets of target and private indices are disjoint types. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Interval
open Finset
open scoped symmDiff
variable {r p h u B L k q m N : ℕ} {P : Type} [DecidableEq P]
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
  {J K E Z : Selection p} {S T : Selection h}

section

def mismatch (J Z E : Selection p) := distance (J ∩ E) (Z ∩ E)

theorem corrected (K Z E : Selection p) :
    (align K Z E \ Z).card + (Z \ align K Z E).card = mismatch K Z E := by
  have l : align K Z E \ Z = (K ∩ E) \ (Z ∩ E) := by
    ext i
    simp only [align,mem_sdiff,mem_union,mem_inter]
    tauto
  have q : Z \ align K Z E = (Z ∩ E) \ (K ∩ E) := by
    ext i
    simp only [align,mem_sdiff,mem_union,mem_inter]
    tauto
  rw [l,q]
  rfl

theorem triangle (J K Z E : Selection p) :
    mismatch J K E ≤ mismatch J Z E + mismatch K Z E := by
  apply (distance_triangle _ (Z ∩ E) _).trans_eq
  unfold mismatch distance
  omega

variable {V : Finset P}

end

/-! W.7. Use the same set of pair IDs on entry and exit. The entire cost of a crossing, including one that reaches the maximum, is assigned to actual mark or private changes. -/
section

def repair (K Z E : Selection p) (B : ℕ) :=
  if B ≤ mismatch K Z E then align K Z E else Z
def marks (Z Y : Selection p) := (Y \ Z).card+(Z \ Y).card
def exceed (B n : ℕ) := if B ≤ n then n else 0

theorem pay : marks Z (repair K Z E B) = exceed B (mismatch K Z E) := by
  unfold marks repair exceed
  split
  · exact corrected K Z E
  · simp

open Rack Loom Skew Fan
variable {A : Type} [Fintype A] [DecidableEq A] {x : Loom F}
    {d : Fan A (Fin x.a) (Fin x.h)} {D : Matrix A A F}
    {f : Format A (Key (Fin x.a) (Fin x.h)) F D x.2.1}
    {o : x.Index d} {a : ArrayFor d (Fin x.c) x.tray}
    {y : Ordinary.Answer}

end

end NR53.Interval
