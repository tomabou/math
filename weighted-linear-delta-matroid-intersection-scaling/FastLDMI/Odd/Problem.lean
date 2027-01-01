import FastLDMI.Odd.Leaf

/-!
# A chain of nested requests

Requests are sorted by inclusion. No particular order on the physical
axes is required. The two children inherit that inclusion order.
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}

structure Problem (K : Type) (d p : ℕ) where
  matrix : Sq K d
  sets : Fin p → Flags d
  rows : Rect K p d

abbrev Solutions (K : Type) (d p : ℕ) := Fin p → Answer K d

namespace Problem

variable (P : Problem K d p)

structure Valid : Prop where
  alt : Alt P.matrix
  order : ∀ i j, i ≤ j → mask (P.sets i) ⊆ mask (P.sets j)
  lines : ∀ i, BorderedLine P.matrix (mask (P.sets i)) (P.rows i)

def Correct (X : Solutions K d p) :=
  ∀ i, Answers P.matrix (P.sets i) (P.rows i) (X i)

def Covers (D : Flags d) := ∀ i, mask (P.sets i) ⊆ mask D
def Common (D : Flags d) := ∀ i, mask D ⊆ mask (P.sets i)

def slice (h : Fin m → Fin p) : Problem K d m :=
  ⟨P.matrix,P.sets ∘ h,P.rows.submatrix h id⟩

def shrink (g : Fin m → Fin d) : Problem K m p :=
  ⟨P.matrix.submatrix g g,fun i j => P.sets i (g j),P.rows.submatrix id g⟩

def inflate (g : Fin m → Fin d) (x : Solutions K m p) : Solutions K d p :=
  fun i => (scatter g (x i).1,(x i).2)

def rebase (B : Sq K d) (D : Flags d) : Problem K d p :=
  ⟨B,fun i j => P.sets i j && !D j,of fun i => rhs B (mask D) (P.rows i)⟩

def back (B : Sq K d) (D : Flags d) (x : Solutions K d p) : Solutions K d p :=
  fun i => (recover B (mask D) (P.rows i) (x i).1 (x i).2,(x i).2)

omit [Field K] in
theorem shrink_mask (g : Fin m → Fin d) (i : Fin p) :
    mask ((P.shrink g).sets i) = pick g (mask (P.sets i)) := by
  ext j; simp [shrink,pick]

theorem rebase_mask (B : Sq K d) (D : Flags d) (i : Fin p) :
    mask ((P.rebase B D).sets i) = mask (P.sets i) \ mask D := by
  ext j; simp [rebase]

variable {P} {g : Fin m → Fin d} {h : Fin r → Fin p}

theorem Valid.slice (v : P.Valid) (s : Monotone h) : (P.slice h).Valid :=
  ⟨v.alt,fun i j e => v.order (h i) (h j) (s e),fun i => v.lines (h i)⟩

theorem Valid.shrink (v : P.Valid) (e : Chosen D g) (w : P.Covers D) :
    (P.shrink g).Valid := by
  refine ⟨⟨fun i => v.alt.diag _,fun i j => v.alt.skew _ _⟩,fun i j a => ?_,fun i => ?_⟩
  · rw [shrink_mask,shrink_mask]; exact pick_mono _ (v.order _ _ a)
  · rw [shrink_mask]; exact take_line e (w i) (v.lines i)

theorem Correct.inflate {x : Solutions K m p} (e : Chosen D g)
    (w : P.Covers D) (c : (P.shrink g).Correct x) : P.Correct (Problem.inflate g x) := by
  intro i
  obtain ⟨z,n⟩ := c i
  rw [shrink_mask] at z
  exact ⟨lift_border e (w i) z,scatter_nonzero e n⟩

theorem Valid.rebase (v : P.Valid) (alt : Alt B) (e : LDMI.Pivot P.matrix (mask D) B)
    (w : P.Common D) : (P.rebase B D).Valid := by
  refine ⟨alt,fun i j a => ?_,fun i => ?_⟩
  · rw [rebase_mask,rebase_mask]
    exact sdiff_subset_sdiff (v.order i j a) (Subset.refl _)
  · rw [rebase_mask]
    exact project_line e v.alt alt (w i) (v.lines i)

theorem Correct.back {x : Solutions K d p} (v : P.Valid) (alt : Alt B)
    (e : LDMI.Pivot P.matrix (mask D) B) (w : P.Common D)
    (c : (P.rebase B D).Correct x) : P.Correct (P.back B D x) := by
  intro i
  obtain ⟨z,n⟩ := c i
  rw [rebase_mask] at z
  exact ⟨restore e v.alt alt (w i) z,recover_nonzero B (P.rows i) z n⟩

end Problem
end
end FastLDMI.Odd
