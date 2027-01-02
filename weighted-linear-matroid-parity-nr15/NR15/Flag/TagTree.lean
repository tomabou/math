import NR15.Flag.Trim

/-! Read immutable label descriptions by a stack machine. A leaf
records a real label. A branch contains an ordered list of child
addresses. Shared subtrees can be used by arbitrary later roots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.TagTree
open NR53 NR15.Run NR15.Root.DNS Finset RangeCheck
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {i j k l n m a b c : ℕ}
    {ι : Type*} {T : ι → ℝ} {S Q : Finset ℕ}

abbrev Node := Bool × Ids
abbrev Array := Mem Node
abbrev Mark := ℕ × ℕ
abbrev Frames := ℕ × Mem Mark
abbrev State := Frames × Book
def leaf (i : ℕ) : Node := (true,i,fun _ => 0)
def branch (x : Ids) : Node := (false,x)
def put (z : Book) (i : ℕ) : Book :=
  if (decide (z.2 i < z.1.1) && decide (z.1.2 (z.2 i) = i)) then z else z.push i

theorem printed {z : Book} (u : z.Good S) : (put z i).Good (insert i S) := by
  unfold put
  split
  next e =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at e
    have h : i ∈ S := e.2 ▸ u.lists.get e.1
    rwa [insert_eq_of_mem h]
  next e =>
    apply u.push
    intro h
    obtain ⟨a,b⟩ := u.rank h
    exact e (by simp [a,b])

def push (x : Frames) (v : Mark) : Frames := (x.1+1,store x.2 x.1 v)
def pop (x : Frames) : Frames := (x.1-1,x.2)
def last (x : Frames) := x.2 (x.1-1)
def child (x : Frames) (i j k : ℕ) := push (push (pop x) (i,j+1)) (k,0)
def step (t : Array) (x : State) : State :=
  if x.1.1 = 0 then x else
  let u := last x.1
  let y := t u.1
  if y.1 then (pop x.1,put x.2 y.2.1)
  else if u.2 < y.2.1 then (child x.1 u.1 u.2 (y.2.2 u.2),x.2) else (pop x.1,x.2)
def loop (t : Array) (x : State) := scan x (fun _ => step t)

def Same (x y : Frames) := x.1 = y.1 ∧ ∀ i < x.1, x.2 i = y.2 i

theorem Same.trans {x y z : Frames} (a : Same x y) (b : Same y z) : Same x z :=
  ⟨a.1.trans b.1,fun i u => (a.2 i u).trans (b.2 i (by rw [← a.1]; exact u))⟩

theorem Same.push {x y : Frames} (a : Same x y) (v : Mark) :
    Same (TagTree.push x v) (TagTree.push y v) := by
  refine ⟨congrArg Nat.succ a.1,?_⟩
  intro i h
  change i < x.1+1 at h
  simp only [TagTree.push,← a.1]
  by_cases t : i = x.1
  · simp [t]
  rw [store_other _ _ t,store_other _ _ t]
  exact a.2 _ (by omega)

end NR15.Flag.TagTree
