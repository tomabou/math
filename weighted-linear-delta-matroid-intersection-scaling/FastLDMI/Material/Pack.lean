import FastLDMI.Material.Scope

/-!
# Building the indexed tape

The collected gate list is explicitly traversed to obtain its length.
Each indexed access to the linked list walks from its head. Only the
materialized array is subsequently accessed by a single index.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}
variable {U : Type}

def countList : (xs : List U) → Result (Bound xs.length)
  | [] => ⟨⟨0,rfl⟩,1+1+1⟩
  | _::xs =>
    let z := countList xs
    ⟨⟨z.value.length+1,by rw [z.value.correct,List.length_cons]⟩,1+1+1+z.cost+1+1⟩

theorem countList_eq (xs : List U) :
    countList xs = ⟨Bound.given xs.length,3+5*xs.length⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [countList]
    congr 1
    · exact Bound.eq_given _
    simp only [List.length_cons,ih]
    omega

def readAt : (xs : List U) → Fin xs.length → Result U
  | x::_, ⟨0,_⟩ => ⟨x,1+1+1⟩
  | _::xs, ⟨i+1,h⟩ =>
    let t := readAt xs ⟨i,Nat.lt_of_succ_lt_succ h⟩
    ⟨t.value,1+1+1+1+1+t.cost⟩

theorem readAt_spec (xs : List U) (i : Fin xs.length) :
    (readAt xs i).value = xs.get i ∧ (readAt xs i).cost ≤ 3+5*xs.length := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    obtain ⟨_|i,h⟩ := i
    · simp [readAt]
    · have y := ih ⟨i,Nat.lt_of_succ_lt_succ h⟩
      simp only [readAt,List.get_cons_succ,List.length_cons,y.1]
      exact ⟨trivial,by omega⟩

def indexList (xs : List U) :=
  let c := countList xs
  let y := tabulate c.value (readAt xs)
  (⟨y.value,1+c.cost+1+y.cost⟩ : Result (Fin xs.length → U))

def indexCost (k : ℕ) := 1+(3+5*k)+1+loopCost k (3+5*k)

theorem index_spec (xs : List U) :
    (indexList xs).value = xs.get ∧ (indexList xs).cost ≤ indexCost xs.length := by
  obtain ⟨v,b⟩ := tabulate_spec (Bound.given xs.length) (readAt xs)
    (T:=3+5*xs.length) (fun i => (readAt_spec _ i).2)
  simp only [indexList,countList_eq,v,indexCost]
  exact ⟨funext fun i => (readAt_spec xs i).1,by omega⟩

def bundle (head : List (Ink K n)) (f : Fin k → Line K n) : Result (Tape K n k) :=
  let r := tabulate (Bound.given k) fun i => tabulate (Bound.given n) fun j =>
    ⟨-(f i).gate.row j,2+1+1+2+1⟩
  let z := tabulate (Bound.given k) fun i => ⟨(f i).gate.zone,2+1+1⟩
  let b := tabulate (Bound.given k) fun i => ⟨(f i).gate.broad,2+1+1⟩
  let q := tabulate (Bound.given k) fun i => ⟨(f i).gate.hub,2+1+1⟩
  let u := tabulate (Bound.given k) fun i => ⟨(f i).tail,2+1⟩
  ⟨⟨⟨of r.value,z.value,b.value⟩,q.value,head,u.value⟩,1+r.cost+1+z.cost+
    1+b.cost+1+q.cost+1+u.cost+3+4⟩

def bundleCost (n k : ℕ) := 1+rowCost k n 7+1+loopCost k 4+
  1+loopCost k 4+1+loopCost k 4+1+loopCost k 3+3+4

theorem bundle_eq (head : List (Ink K n)) (f : Fin k → Line K n) :
    bundle head f = ⟨makeTape head f,bundleCost n k⟩ := by
  simp only [bundle,tabulate_uniform,makeTape,Pi.neg_def]
  rfl

def Code.pack (c : Code K n) :=
  let y := indexList c.body
  let t := bundle c.head y.value
  (⟨t.value,2+y.cost+2+t.cost⟩ : Result (Tape K n c.body.length))

theorem Code.pack_spec (c : Code K n) (pos : 0 < n) (a : c.body.length ≤ n) :
    c.pack.value = c.tape ∧ c.pack.cost ≤ 256*n*n := by
  obtain ⟨v,w⟩ := index_spec c.body
  simp only [pack,v,bundle_eq]
  refine ⟨rfl,?_⟩
  unfold indexCost loopCost at w
  unfold bundleCost rowCost loopCost
  nlinarith

end
end FastLDMI.Material
