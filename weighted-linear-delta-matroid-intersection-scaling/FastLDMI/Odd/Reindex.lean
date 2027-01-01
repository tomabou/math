import FastLDMI.Odd.Prepare

/-!
# Materializing the subproblem tables

A slice uses the contiguous rows with an explicit offset. Shrinking
instead reads a precomputed index array for each row or column.
Merging solutions moves a pair of a row reference and a scalar.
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

def offset (k : ℕ) (h : k+m ≤ p) (i : Fin m) : Fin p := ⟨k+i.val,by omega⟩

def sliceRun (P : Problem K d p) (k : ℕ) (h : k+m ≤ p) : Result (Problem K d m) :=
  let t := tabulate (Bound.given m) fun i => tabulate (Bound.given d) fun j =>
    ⟨P.sets (offset k h i) j,1+1+1+1+1+1+1⟩
  let z := tabulate (Bound.given m) fun i => tabulate (Bound.given d) fun j =>
    ⟨P.rows (offset k h i) j,1+1+1+1+1+1+1⟩
  ⟨⟨P.matrix,t.value,of z.value⟩,1+t.cost+1+z.cost+1+3⟩

def firstRun (P : Problem K d p) (q : Fin (p+1)) :=
  sliceRun (m:=q.val) P 0 (by omega)

def lastRun (P : Problem K d p) (q : Fin (p+1)) :=
  sliceRun (m:=p-q.val) P q.val (by omega)

def sliceCost (d m : ℕ) := 1+rowsCost m d 7+1+rowsCost m d 7+1+3

omit [Field K] in
theorem first_eq (P : Problem K d p) (q : Fin (p+1)) :
    firstRun P q = ⟨P.slice (early q),sliceCost d q.val⟩ := by
  have e : offset (m:=q.val) (p:=p) 0 (by omega) = early q := by
    ext i; simp [offset,early]
  simp only [firstRun,sliceRun,tabulate_uniform,e]
  rfl

omit [Field K] in
theorem last_eq (P : Problem K d p) (q : Fin (p+1)) :
    lastRun P q = ⟨P.slice (late q),sliceCost d (p-q.val)⟩ := by
  simp only [lastRun,sliceRun,tabulate_uniform]
  rfl

def shrinkRun (P : Problem K d p) (g : Fin m → Fin d) : Result (Problem K m p) :=
  let a := tabulate (Bound.given m) fun i => tabulate (Bound.given m) fun j =>
    ⟨P.matrix (g i) (g j),1+2+2+5⟩
  let u := tabulate (Bound.given p) fun i => tabulate (Bound.given m) fun j =>
    ⟨P.sets i (g j),1+2+5⟩
  let z := tabulate (Bound.given p) fun i => tabulate (Bound.given m) fun j =>
    ⟨P.rows i (g j),1+2+5⟩
  ⟨⟨of a.value,u.value,of z.value⟩,1+a.cost+1+u.cost+1+z.cost+3⟩

def shrinkCost (m p : ℕ) := 1+rowsCost m m 10+1+rowsCost p m 8+1+rowsCost p m 8+3

omit [Field K] in
theorem shrink_eq (P : Problem K d p) (g : Fin m → Fin d) :
    shrinkRun P g = ⟨P.shrink g,shrinkCost m p⟩ := by
  simp only [shrinkRun,tabulate_uniform]; rfl

def mergeRun (q : Fin (p+1)) (l : Solutions K d q.val) (r : Solutions K d (p-q.val)) :=
  tabulate (Bound.given p) fun i => ⟨merge q l r i,1+1+1+1+1+1+2⟩

omit [Field K] in
theorem merge_eq (q : Fin (p+1)) (l : Solutions K d q.val) (r : Solutions K d (p-q.val)) :
    mergeRun q l r = ⟨merge q l r,loopCost p 8⟩ := tabulate_uniform _ _ _

end
end FastLDMI.Odd
