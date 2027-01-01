import FastLDMI.Sweep.Serial

/-!
# Recursive evaluation of all pre-change hub rows

The recursive parameter k is the length of the actual schedule. Cuts
only copy row references. The right-hand base is initialized through
the previously verified two-orientation product.
-/

namespace FastLDMI.Sweep

open MM MM.Schur Matrix Finset TimeSplit
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}

inductive Part : {k m : ℕ} → (Fin m → Fin k) → Type
  | left (k : ℕ) : Part (before k)
  | right (k : ℕ) : Part (after k)

variable {f : Fin m → Fin k}

def select {A : Type} (_ : Part f) (v : Fin k → A) :=
  tabulate (Bound.given m) fun i => ⟨v (f i),1+1+1+1+1⟩

theorem select_eq {A : Type} (e : Part f) (v : Fin k → A) :
    select e v = ⟨v ∘ f,loopCost m 5⟩ := by
  simp only [select,tabulate_uniform]; rfl

abbrev Frame (K : Type) (k n : ℕ) :=
  Scheme K k n × (Fin k → Fin n) × Rect K k n

def crop (e : Part f) (S : Scheme K k n) (q : Fin k → Fin n) (X : Rect K k n) :
    Result (Frame K m n) :=
  let c := select e S.rho
  let w := select e S.zone
  let b := select e S.broad
  let a := select e q
  let x := select e X
  ⟨(⟨of c.value,w.value,b.value⟩,a.value,of x.value),
    1+c.cost+1+w.cost+1+b.cost+1+a.cost+1+x.cost+3+2+2⟩

def cropCost (m : ℕ) :=
  1+loopCost m 5+1+loopCost m 5+1+loopCost m 5+1+loopCost m 5+1+loopCost m 5+3+2+2

omit [Field K] in
theorem crop_eq (e : Part f) (S : Scheme K k n) (q : Fin k → Fin n) (X : Rect K k n) :
    crop e S q X = ⟨(S.restrict f,q ∘ f,draw X f),cropCost m⟩ := by
  simp only [crop,select_eq]; rfl

def plus (X Y : Rect K m n) : Result (Rect K m n) :=
  let z := tabulate (Bound.given m) fun i => tabulate (Bound.given n) fun j =>
    ⟨X i j + Y i j,5+5+1⟩
  ⟨of z.value,z.cost⟩

theorem plus_eq (X Y : Rect K m n) :
    plus X Y = ⟨X+Y,rowCost m n 11⟩ := by
  simp only [plus,tabulate_uniform]; rfl

def stackRun (L : Rect K (early k) n) (R : Rect K (late k) n) : Result (Rect K k n) :=
  let z := tabulate (Bound.given k) fun i => ⟨merge L R i,1+1+1+1+1+1+1⟩
  ⟨of z.value,z.cost⟩

omit [Field K] in
theorem stack_eq (L : Rect K (early k) n) (R : Rect K (late k) n) :
    stackRun (k:=k) L R = ⟨stack L R,loopCost k 7⟩ := by
  simp only [stackRun,tabulate_uniform]; rfl

/-- The first six control ticks on a non-leaf read k, branch, halve,
subtract and save the sizes. Explicit argument and result references
are charged before each subcall. -/
def walk {k : ℕ} (d : Bank) (H : ℕ) (S : Scheme K k n) (q : Fin k → Fin n)
    (X : Rect K k n) : Result (Rect K k n) :=
  if h : 1 < k then
    let a := crop (.left k) S q X
    let b := crop (.right k) S q X
    let l := walk d H a.value.1 a.value.2.1 a.value.2.2
    let y := cross d H a.value.1 l.value b.value.2.1
    let plusR := plus b.value.2.2 y.value
    let r := walk d H b.value.1 b.value.2.1 plusR.value
    let t := stackRun (k:=k) l.value r.value
    ⟨t.value,6+a.cost+1+b.cost+1+5+l.cost+1+5+y.cost+1+3+plusR.cost+1+5+r.cost+1+3+t.cost⟩
  else ⟨X,1+1+1+1⟩
termination_by k
decreasing_by
  · exact early_lt h
  · exact late_lt h

def mergeCost (k n : ℕ) :=
  6 + cropCost (early k) + 1 + cropCost (late k) + 1 + 5 + 1 + 5 + 1 + 3 +
  rowCost (late k) n 11 + 1 + 5 + 1 + 3 + loopCost k 7

end
end FastLDMI.Sweep
