import FastLDMI.Odd.Rows

/-!
# Building and merging the two children

The return from each call expands compact axes in a single
rectangular product. The second return also restores the original
basis by its batched backward transform.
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

def inflateRun (bank : Bank) (g : Fin m → Fin d) (x : Solutions K m p) :
    Result (Solutions K d p) :=
  let E := tabulate (Bound.given m) fun i => tabulate (Bound.given d) fun j =>
    ⟨if g i = j then (1:K) else 0,2+1+1+1+1⟩
  let z := tabulate (Bound.given p) fun i => tabulate (Bound.given m) fun j =>
    ⟨(x i).1 j,2+1+2⟩
  let v := TimeSplit.run bank (of z.value) (of E.value)
  let y := tabulate (Bound.given p) fun i => ⟨(v.value i,(x i).2),2+3+2⟩
  ⟨y.value,1+E.cost+1+z.cost+1+v.cost+1+y.cost⟩

def inflateCost (bank : Bank) (K : Type) [Field K] (d m p : ℕ) :=
  1+rowsCost m d 6+1+rowsCost p m 5+1+TimeSplit.time bank K p m d+1+loopCost p 7

theorem inflate_eq (h : bank.Good) (g : Fin m → Fin d) (x : Solutions K m p) :
    inflateRun bank g x = ⟨Problem.inflate g x,inflateCost bank K d m p⟩ := by
  simp only [inflateRun,tabulate_uniform,TimeSplit.run_eq h]
  rfl

namespace Partition

variable (bank : Bank) (b : Partition K d p) (P : Problem K d p)

def runFirst : Result (Problem K b.left.size b.cut.val) :=
  let a := firstRun P b.cut
  let z := shrinkRun a.value b.left.index
  ⟨z.value,2+a.cost+3+z.cost⟩

def runSecond : Result (Problem K b.right.size (p-b.cut.val)) :=
  let a := lastRun P b.cut
  let z := rebaseRun bank b.matrix b.pivot a.value
  let w := shrinkRun z.value b.right.index
  ⟨w.value,2+a.cost+3+z.cost+3+w.cost⟩

def runJoin (x : Solutions K b.left.size b.cut.val)
    (y : Solutions K b.right.size (p-b.cut.val)) : Result (Solutions K d p) :=
  let a := lastRun P b.cut
  let l := inflateRun bank b.left.index x
  let r := inflateRun bank b.right.index y
  let t := backRun bank b.matrix b.pivot a.value r.value
  let z := mergeRun b.cut l.value t.value
  ⟨z.value,2+a.cost+3+l.cost+3+r.cost+3+t.cost+2+z.cost⟩

def firstCost := 2+sliceCost d b.cut.val+3+shrinkCost b.left.size b.cut.val
def secondCost := 2+sliceCost d (p-b.cut.val)+3+rebaseCost bank K d (p-b.cut.val)+3+
  shrinkCost b.right.size (p-b.cut.val)
def joinCost := 2+sliceCost d (p-b.cut.val)+3+inflateCost bank K d b.left.size b.cut.val+3+
  inflateCost bank K d b.right.size (p-b.cut.val)+3+backCost bank K d (p-b.cut.val)+2+loopCost p 8

omit [Field K] in
theorem runFirst_eq : b.runFirst P = ⟨b.first P,b.firstCost⟩ := by
  simp only [runFirst,first_eq,shrink_eq]; rfl

theorem runSecond_eq (h : bank.Good) : b.runSecond bank P = ⟨b.second P,b.secondCost bank⟩ := by
  simp only [runSecond,last_eq,rebase_eq h,shrink_eq]; rfl

theorem runJoin_eq (h : bank.Good) (x : Solutions K b.left.size b.cut.val)
    (y : Solutions K b.right.size (p-b.cut.val)) :
    b.runJoin bank P x y = ⟨b.join P x y,b.joinCost bank⟩ := by
  simp only [runJoin,last_eq,inflate_eq h,back_eq h,merge_eq]; rfl

end Partition
end
end FastLDMI.Odd
