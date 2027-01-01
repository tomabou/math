import FastLDMI.Blocking.ReplayRun
import FastLDMI.Blocking.Nested

/-! # Roots of persistent arrays
`levels` is a logical index. The actual heights used by both path
operations come from `heightRun`. The constant table is one tagged
pointer, with no full-array initialization. -/
namespace FastLDMI.Blocking.Sparse.Path
open MM
variable {n : ℕ} {A B C K : Type}

abbrev Root (n : ℕ) (A : Type) := Trie A (levels n)

def root (n : ℕ) (v : A) : Result (Root n A) := ⟨.flat v,1+1⟩

def see (x : Root n A) (i : Fin n) (k : ℕ) (e : k = levels n) :=
  Trie.get (h:=k) (cast (congrArg (Trie A) e.symm) x) i.val

def alter (x : Root n A) (i : Fin n) (a : A) (k : ℕ) (e : k = levels n) :
    Result (Root n A) :=
  let y := Trie.put (h:=k) (cast (congrArg (Trie A) e.symm) x) i.val a
  ⟨cast (congrArg (Trie A) e) y.value,y.cost⟩

theorem see_ok (x : Root n A) (i : Fin n) (k : ℕ) (e : k = levels n) :
    see x i k e = x.get i.val := by subst k; rfl

theorem alter_ok (x : Root n A) (i : Fin n) (a : A) (k : ℕ) (e : k = levels n) :
    alter x i a k e = x.put i.val a := by subst k; rfl

def read (x : Root n A) (i : Fin n) : Result A :=
  let h := heightRun n
  let y := see x i h.value (height_exact n).1
  ⟨y.value,1+h.cost+y.cost⟩

def store (x : Root n A) (i : Fin n) (a : A) : Result (Root n A) :=
  let h := heightRun n
  let y := alter x i a h.value (height_exact n).1
  ⟨y.value,1+h.cost+y.cost⟩

def view (r : Result (Root n A)) := Result.mk (Trie.data r.value) r.cost

theorem read_ok (x : Root n A) (i : Fin n) : read x i = lookup x.data i := by
  rw [read]
  simp only [see_ok,lookup_exact]

theorem store_ok (x : Root n A) (i : Fin n) (a : A) :
    view (store x i a) = edit x.data i a := by
  simp only [view,store,alter_ok,edit_exact]

theorem store_cell (x : Root n A) (i : Fin n) (a : A) :
    (store x i a).value.data = Function.update x.data i a := by
  exact congrArg Result.value (store_ok x i a)

theorem store_cost (x : Root n A) (i : Fin n) (a : A) :
    (store x i a).cost = 1+(heightRun n).cost+(3+12*levels n) :=
  congrArg Result.cost (store_ok x i a)

theorem read_cost (x : Root n A) (i : Fin n) :
    (read x i).cost = 1+(heightRun n).cost+(2+9*levels n) :=
  congrArg Result.cost (read_ok x i)

def flag : List (Fin n) → Result (Root n Bool)
  | [] =>
    let a := root n false
    ⟨a.value,2+1+a.cost⟩
  | i::l =>
    let t := flag l
    let a := store t.value i true
    ⟨a.value,2+2+1+t.cost+1+3+a.cost⟩

theorem flag_ok (l : List (Fin n)) : view (flag l) = Replay.flagRun l := by
  induction l with
  | nil => simp only [flag,view,root,Trie.data_flat,Replay.flagRun]
  | cons i l ih =>
    rw [Replay.flagRun,flag]
    simp only [← ih,view,store_cell,store_cost,edit]

variable [Field K] [DecidableEq K]

theorem root_ok (n : ℕ) (K : Type) [Field K] [DecidableEq K] (a : A) :
    view (root n a) = (Leaf.fill (K:=K) (n:=n)).run a := by
  simp only [view,root,Trie.data_flat,Leaf.run]

def outer (p : Start K n A B C) (q : Scan K n A B C) (a : A) (z : C) :
    List (Fin n) → Result (Root n C)
  | [] =>
    let t := root n z
    ⟨t.value,2+t.cost⟩
  | i::l =>
    let u := outer p q a z l
    let t := p.run (a,i)
    let r := pass q (a,i) t.value.1 t.value.2
    let v := store u.value i r.value
    ⟨v.value,2+2+1+u.cost+2+t.cost+2+1+r.cost+3+v.cost⟩

theorem outer_ok (p : Start K n A B C) (q : Scan K n A B C) (a : A) (z : C)
    (l : List (Fin n)) :
    view (outer p q a z l) = nested p q a z l := by
  induction l with
  | nil => simp only [view,outer,nested,root,Trie.data_flat]
  | cons i l ih =>
    rw [nested,outer]
    simp only [← ih,view,store_cell,store_cost,edit]

end FastLDMI.Blocking.Sparse.Path
