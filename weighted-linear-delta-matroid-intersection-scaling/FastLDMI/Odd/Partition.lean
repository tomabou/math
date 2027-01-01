import FastLDMI.Odd.Scan

/-!
# Splitting a nested family of odd kernel problems

The left side restricts to a support of size at most half. On the right
we pivot on a common regular submatrix. Its deficiency is at most two,
so at most one extra axis beyond the rounded-up half is needed.
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}
variable {P : Problem K d p} {q : Fin (p+1)} {s : Seed} {bank : Bank}
   {X : Solutions K d p} {g : Fin m → Fin d}

structure Partition (K : Type) (d p : ℕ) where
  cut : Fin (p+1)
  left : Selection d
  pivot : Flags d
  matrix : Sq K d
  right : Selection d

namespace Partition

variable (b : Partition K d p) (P : Problem K d p)

structure Valid : Prop where
  cut_eq : b.cut = P.cut
  small : Chosen (P.lastSmall b.cut) b.left.index
  rest : Chosen (residualMask b.cut b.pivot) b.right.index
  rows : RowBasis (clip P.matrix (mask (P.firstLarge b.cut))) b.pivot
  alt : Alt b.matrix
  swap : LDMI.Pivot P.matrix (mask b.pivot) b.matrix

def first := (P.slice (early b.cut)).shrink b.left.index

def large := (P.slice (late b.cut)).rebase b.matrix b.pivot

def second := (b.large P).shrink b.right.index

def join (x : Solutions K b.left.size b.cut.val)
    (y : Solutions K b.right.size (p-b.cut.val)) :=
  merge b.cut (Problem.inflate b.left.index x)
    ((P.slice (late b.cut)).back b.matrix b.pivot (Problem.inflate b.right.index y))

variable {b P}

theorem Valid.left_bound (h : b.Valid P) (v : P.Valid) :
    b.left.size ≤ d/2 := by rw [h.small.card,h.cut_eq]; exact v.left.2

theorem Valid.right_bound (h : b.Valid P) (v : P.Valid) :
    b.right.size ≤ d - d/2 + 1 := by
  rw [h.rest.card,h.cut_eq]
  have u := h.rows
  rw [h.cut_eq] at u
  exact leftover v u

theorem Valid.progress (h : b.Valid P) (v : P.Valid) (w : 8 < d) :
    b.left.size < d ∧ b.right.size < d := by
  have := h.left_bound v
  have := h.right_bound v
  omega

theorem Valid.covers (h : b.Valid P) (v : P.Valid) :
    (P.slice (early b.cut)).Covers (P.lastSmall b.cut) := by
  rw [h.cut_eq]; exact v.left.1

theorem Valid.common (h : b.Valid P) (v : P.Valid) :
    (P.slice (late b.cut)).Common b.pivot := by
  intro i
  apply Subset.trans (selected h.rows)
  have w : (P.slice (late b.cut)).Common (P.firstLarge b.cut) := by
    rw [h.cut_eq]; exact v.right
  exact w i

theorem residual_covers (b : Partition K d p) (P : Problem K d p) :
    (b.large P).Covers (residualMask b.cut b.pivot) := by
  intro i
  rw [large,Problem.rebase_mask,retained i]
  exact fun _ u => mem_compl.mpr (mem_sdiff.mp u).2

theorem Valid.first (h : b.Valid P) (v : P.Valid) : (b.first P).Valid :=
  (v.slice (early_order _)).shrink h.small (h.covers v)

theorem Valid.large (h : b.Valid P) (v : P.Valid) : (b.large P).Valid :=
  (v.slice (late_order _)).rebase h.alt h.swap (h.common v)

theorem Valid.second (h : b.Valid P) (v : P.Valid) : (b.second P).Valid :=
  (h.large v).shrink h.rest (b.residual_covers P)

theorem Valid.join (h : b.Valid P) (v : P.Valid)
    {x : Solutions K b.left.size b.cut.val} {y : Solutions K b.right.size (p-b.cut.val)}
    (l : (b.first P).Correct x) (r : (b.second P).Correct y) :
    P.Correct (b.join P x y) :=
  stitch (Problem.Correct.inflate h.small (h.covers v) l)
    (Problem.Correct.back (v.slice (late_order _)) h.alt h.swap (h.common v)
      (Problem.Correct.inflate h.rest (b.residual_covers P) r))

end Partition
end
end FastLDMI.Odd
