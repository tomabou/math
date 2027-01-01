import FastLDMI.Odd.Reindex

/-!
# Simultaneous forward and backward transforms

Each batch uses one actual rectangular multiplication and scalar
tabulation. The pivot is shared by every row of the batch.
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

def mapRows (bank : Bank) (B : Sq K d) (x : Rect K p d) : Result (Rect K p d) :=
  let a := tabulate (Bound.given d) fun i => tabulate (Bound.given d) fun j =>
    ⟨B j i,1+1+1+1+1⟩
  let y := TimeSplit.run bank x (of a.value)
  ⟨y.value,1+a.cost+1+y.cost⟩

def mapCost (bank : Bank) (K : Type) [Field K] (d p : ℕ) :=
  1+rowsCost d d 5+1+TimeSplit.time bank K p d d

theorem mapRows_eq (h : bank.Good) (B : Sq K d) (x : Rect K p d) :
    mapRows bank B x = ⟨of (fun i => B *ᵥ x i),mapCost bank K d p⟩ := by
  simp only [mapRows,tabulate_uniform,TimeSplit.run_eq h]
  congr 1
  ext i j
  simp only [mul_apply,of_apply,mulVec,dotProduct,mul_comm]

def rebaseRun (bank : Bank) (B : Sq K d) (D : Flags d) (P : Problem K d p) :
    Result (Problem K d p) :=
  let t := tabulate (Bound.given p) fun i => tabulate (Bound.given d) fun j =>
    ⟨P.sets i j && !D j,1+5+1+2+1⟩
  let f := tabulate (Bound.given p) fun i => tabulate (Bound.given d) fun j =>
    ⟨if D j then P.rows i j else 0,2+1+1+5+1⟩
  let z := mapRows bank B (of f.value)
  let y := tabulate (Bound.given p) fun i => tabulate (Bound.given d) fun j =>
    ⟨P.rows i j - z.value i j,1+5+5+1⟩
  ⟨⟨B,t.value,of y.value⟩,1+t.cost+1+f.cost+1+z.cost+1+y.cost+3⟩

def rebaseCost (bank : Bank) (K : Type) [Field K] (d p : ℕ) :=
  1+rowsCost p d 10+1+rowsCost p d 10+1+mapCost bank K d p+1+rowsCost p d 12+3

theorem rebase_eq (h : bank.Good) (B : Sq K d) (D : Flags d) (P : Problem K d p) :
    rebaseRun bank B D P = ⟨P.rebase B D,rebaseCost bank K d p⟩ := by
  simp only [rebaseRun,tabulate_uniform,mapRows_eq h]
  have e (i) : of (fun i j => if D j then P.rows i j else 0) i = keep (mask D) (P.rows i) := by
    ext j; simp [keep,swapOn]
  simp only [of_apply,e]
  rfl

def backRun (bank : Bank) (B : Sq K d) (D : Flags d) (P : Problem K d p)
    (x : Solutions K d p) : Result (Solutions K d p) :=
  let f := tabulate (Bound.given p) fun i => tabulate (Bound.given d) fun j =>
    ⟨(x i).1 j - (x i).2 * (if D j then P.rows i j else 0),5+3+1+1+2+1+1+5+1⟩
  let z := mapRows bank B (of f.value)
  let y := tabulate (Bound.given p) fun i =>
    let a := tabulate (Bound.given d) fun j =>
      ⟨if D j then z.value i j else (x i).1 j,2+1+5+5⟩
    ⟨(a.value,(x i).2),1+a.cost+3+2⟩
  ⟨y.value,1+f.cost+1+z.cost+1+y.cost⟩

def backCost (bank : Bank) (K : Type) [Field K] (d p : ℕ) :=
  1+rowsCost p d 20+1+mapCost bank K d p+1+loopCost p (1+loopCost d 13+3+2)

theorem back_eq (h : bank.Good) (B : Sq K d) (D : Flags d) (P : Problem K d p)
    (x : Solutions K d p) :
    backRun bank B D P x = ⟨P.back B D x,backCost bank K d p⟩ := by
  simp only [backRun,tabulate_uniform,mapRows_eq h]
  congr 1
  ext i j
  · simp [Problem.back,recover,keep,swapOn,Pi.sub_def,Pi.smul_def]
    rfl
  · rfl

end
end FastLDMI.Odd
