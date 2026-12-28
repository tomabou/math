import GMP.Outer.Scales
import GMP.Time.Lookup
import GMP.Structures.Auto
import GMP.Structures.Generate
import GMP.Queries.Digit.Walk

/-!
# A comparison tournament

Positive priorities are live. Zero denotes an unused slot. The
second scalar of every cell is the name of a winning leaf. Hence
the minimum can be read or erased without following child links.
-/

namespace GMP.Search.Tournament

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Cell := ℕ × ℕ
abbrev Data := Array Cell
abbrev Names := ℕ → ℕ

def empty : Cell := (0,0)

def item (x i : ℕ) : Cell := if x = 0 then empty else (x,i)

def win (a b : Cell) : Cell :=
  if a.1 = 0 then b else if b.1 = 0 then a else if a.1 ≤ b.1 then a else b

def get (a : Data) (j : ℕ) := a[j]?.getD empty

def node (a : Data) (j : ℕ) := win (get a (2*j)) (get a (2*j+1))

def compare (x : Cell × Cell) : Run Cell :=
  Cost.branch (Cost.eq x.1.1 0) (fun _ => ret x.2) fun _ =>
  Cost.branch (Cost.eq x.2.1 0) (fun _ => ret x.1) fun _ =>
  Cost.branch (Cost.le x.1.1 x.2.1) (fun _ => ret x.1) fun _ => ret x.2

def peek (a : Data) := Cost.read a 1 empty

def compute (x : Data × ℕ) :=
  Cost.bind (Cost.mul 2 x.2) fun l =>
  Cost.bind (Cost.add l 1) fun r =>
  Cost.bind (Cost.read x.1 l empty) fun u =>
  Cost.bind (Cost.read x.1 r empty) fun v =>
  compare (u,v)

def setItem (x : Cell) :=
  Cost.branch (Cost.eq x.1 0) (fun _ => ret empty) fun _ => ret x

theorem compare_expr : Expr Bit compare := by certify_cost
theorem peek_expr : Expr Bit peek := by unfold peek empty; certify_cost
theorem compute_expr : Expr Bit compute := by
  unfold compute empty
  certify_cost [compare_expr]

theorem setItem_expr : Expr Bit setItem := by unfold setItem empty; certify_cost

theorem setItem_eq (x i : ℕ) : setItem (x,i) = (item x i,2) := by
  by_cases h : x = 0 <;> simp [item,setItem,branch,Cost.eq,ret,h]

theorem compare_spec (a b : Cell) : (compare (a,b)).1 = win a b ∧ (compare (a,b)).2 ≤ 6 := by
  simp [compare,Cost.eq,Cost.le,branch,ret,win]
  split_ifs <;> simp_all

theorem compute_spec (a : Data) (j : ℕ) :
    (compute (a,j)).1 = node a j ∧ (compute (a,j)).2 ≤ 14 := by
  have h := compare_spec (get a (2*j)) (get a (2*j+1))
  simp only [compute,Cost.bind,Cost.mul,Cost.add]
  refine ⟨h.1,?_⟩
  change 1+(1+(1+(1+(compare (get a (2*j),get a (2*j+1))).2+1)+1)+1)+1 ≤ 14
  omega

theorem get_write (a : Data) (i j : ℕ) (x : Cell) (hi : i < a.size) :
    get (a.setIfInBounds i x) j = if i = j then x else get a j := by
  simp only [get,Array.getElem?_setIfInBounds,hi,ite_true]
  split <;> rfl

theorem get_empty (n i : ℕ) : get (Array.replicate n empty) i = empty := by
  rw [get,Array.getElem?_replicate]
  split <;> rfl

def leads (a b : Cell) := 0 < b.1 → 0 < a.1 ∧ a.1 ≤ b.1

theorem leads.refl (a : Cell) : leads a a := fun h => ⟨h,le_rfl⟩

theorem leads.trans {a b c : Cell} (h : leads a b) (k : leads b c) : leads a c := by
  intro pos
  obtain ⟨pb,bc⟩ := k pos
  obtain ⟨pa,ab⟩ := h pb
  exact ⟨pa,ab.trans bc⟩

theorem win_either (a b : Cell) : win a b = a ∨ win a b = b := by
  unfold win
  split_ifs <;> simp

theorem leads_left (a b : Cell) : leads (win a b) a := by
  unfold win leads
  split_ifs <;> omega

theorem leads_right (a b : Cell) : leads (win a b) b := by
  unfold win leads
  split_ifs <;> omega

end GMP.Search.Tournament

