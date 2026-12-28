import GMP.Time.Search.BagQueue

/-!
# Reading the dynamic minimum, including the empty tournament
-/

namespace GMP.Search.Deck

open GMP.Cost GMP.Queries.Digit Tournament

variable {n t i x y r b d c : ℕ} {q : Queue} {s s' : Multiset ℕ} {l : List ℕ}
   {v : Array ℕ} {f : Tournament.Names} {a : ℕ}

def front (q : Queue) := (peek q.2).1.1
def first (q : Queue) := front q - 1

theorem hit (h : Holds n t q s) (_p : t ≤ n) (u : x ∈ s) :
    0 < front q ∧ first q ≤ x := by
  obtain ⟨f,k,_,rfl⟩ := h
  obtain ⟨i,r,m⟩ := bag_iff.mp u
  have g := k.2.minimum.2 i (r.trans_le (fits n)) (by omega)
  exact ⟨g.1,by unfold first front; omega⟩

theorem first_mem (h : Holds n t q s) (p : t ≤ n) (u : 0 < front q) : first q ∈ s := by
  obtain ⟨f,k,e,rfl⟩ := h
  obtain ⟨a,b⟩ := k.2.minimum.1 u
  let i := (peek q.2).1.2
  have m : 0 < f i := b.symm ▸ u
  have l : i < t := lt_of_not_ge (fun y => m.ne' (e _ y))
  apply bag_iff.mpr
  exact ⟨i,l.trans_le p,b.trans (Nat.sub_add_cancel u).symm⟩

theorem front_zero (h : Holds n t q s) (p : t ≤ n) : front q = 0 ↔ s = 0 := by
  constructor
  · intro e
    by_contra k
    obtain ⟨_,g⟩ := Multiset.exists_mem_of_ne_zero k
    exact (hit h p g).1.ne' e
  intro e
  obtain rfl := e
  exact Nat.eq_zero_of_not_pos (fun y => Multiset.notMem_zero _ (first_mem h p y))

theorem taken (h : Holds n t q s) (p : t ≤ n) (u : 0 < front q) :
    ∃ r, Holds n t (pop q).1.1 r ∧ s = first q ::ₘ r ∧ (pop q).2 ≤ 12+20*Time.width n := by
  have x := first_mem h p u
  obtain ⟨f,k,e,rfl⟩ := h
  obtain ⟨i,a,b⟩ := bag_iff.mp x
  have m : 0 < f i := by omega
  obtain ⟨y,g,c⟩ := k.pop_min a m
  let j := (pop q).1.2.2
  have v := y.hit (a.trans_le (fits n)) m
  have g₁ : 0 < f j := v.2.1
  have g₂ : f j = front q := v.2.2.1
  have g₃ : j < n := lt_of_not_ge fun w => g₁.ne' (e _ (p.trans w))
  refine ⟨_,⟨_,g,e.clear _,rfl⟩,?_,c⟩
  have r := change_balance (f:=f) g₃ 0
  rw [entry_zero,add_zero,entry,ite_eq_right g₁.ne',g₂,add_comm,Multiset.singleton_add] at r
  exact r.symm

end GMP.Search.Deck

/-!
# The unconsumed suffix of the static high list
-/

namespace GMP.Search.Deck

open GMP.Cost GMP.Queries.Digit Tournament

variable {n t i x y r b d c : ℕ} {q : Queue} {s s' : Multiset ℕ} {l : List ℕ}
   {v : Array ℕ} {f : Tournament.Names} {a : ℕ}

abbrev Row := Array ℕ × ℕ
abbrev Dynamic := ℕ × Queue
abbrev Pad := Row × Dynamic
abbrev Label := ℕ × ℕ

def look (z : Row) := Cost.read z.1 z.2 0
def left (z : Row) := Cost.bind (Cost.size z.1) fun j => Cost.sub j z.2
def advance (z : Row) := Cost.bind (Cost.add z.2 1) fun t => ret (z.1,t)

theorem look_expr : Expr Bit look := by certify_cost
theorem left_expr : Expr Bit left := by certify_cost
theorem advance_checked : Checked Bit advance := by certify_cost

def Stays (z : Row) (l : List ℕ) := z.2 ≤ z.1.size ∧ z.1.toList.drop z.2 = l

variable {w : Row}

theorem initial (v : Array ℕ) : Stays (v,0) v.toList := ⟨Nat.zero_le _,rfl⟩

theorem Stays.look (h : Stays w l) : Deck.look w = (l.head?.getD 0,1) := by
  rw [← h.2]
  simp [Deck.look,Cost.read,List.head?_drop]

theorem Stays.left (h : Stays w l) : Deck.left w = (l.length,3) := by
  rw [← h.2]
  simp [Deck.left,Cost.bind,Cost.size,Cost.sub]

theorem Stays.advance (h : Stays w (x::l)) : Stays (Deck.advance w).1 l := by
  have t := congrArg List.length h.2
  simp only [List.length_drop,Array.length_toList,List.length_cons] at t
  refine ⟨show w.2 + 1 ≤ w.1.size by omega,?_⟩
  change w.1.toList.drop (w.2+1) = _
  rw [← List.drop_drop,h.2]
  rfl

theorem advance_eq (w : Row) : advance w = ((w.1,w.2+1),2) := rfl

def value (l : List ℕ) := l.head?.getD 0

def disabled (z : Label) := Cost.eq z.1 0
def prefer (z : Label) :=
  Cost.branch (Cost.eq z.2 0) (fun _ => ret true)
    (fun _ => Cost.lt z.1 z.2)

theorem prefer_expr : Expr Bit prefer := by certify_cost

theorem prefer_spec (a b : ℕ) :
    (prefer (a,b)).1 = true ↔ b = 0 ∨ a < b := by
  by_cases e : b = 0 <;> simp [prefer,Cost.branch,Cost.eq,e,ret,Cost.lt]

theorem prefer_cost (a b : ℕ) : (prefer (a,b)).2 ≤ 3 := by
  simp only [prefer,Cost.branch,Cost.eq,ret,Cost.lt,decide_eq_true_eq]
  split <;> omega

end GMP.Search.Deck

/-!
# A single extraction from the merged queue
-/

namespace GMP.Search.Deck

open GMP.Cost GMP.Queries.Digit Tournament

variable {n t i x y r b d c : ℕ} {q : Queue} {s s' : Multiset ℕ} {l : List ℕ}
   {v : Array ℕ} {f : Tournament.Names} {a : ℕ}

def takeStatic (z : Pad × ℕ) : Run (Pad × ℕ) :=
  Cost.bind (Cost.frame advance ((z.1.2,z.2),z.1.1)) fun q =>
  ret ((q.2,q.1.1),q.1.2)

def takeDynamic (z : Pad) : Run (Pad × ℕ) :=
  Cost.bind (Cost.frame pop ((z.1,z.2.1),z.2.2)) fun q =>
  Cost.bind (Cost.sub q.2.2.1 1) fun i =>
  ret ((q.1.1,q.1.2,q.2.1),i)

def select (z : Pad × Label) :=
  Cost.branch (Cost.eq z.2.1 0)
    (fun _ => Cost.branch (Cost.eq z.2.2 0) (fun _ => ret (z.1,0)) (fun _ => takeDynamic z.1))
    (fun _ => Cost.branch (prefer z.2) (fun _ => takeStatic (z.1,z.2.1)) (fun _ => takeDynamic z.1))

def pick (z : Pad) :=
  Cost.bind (look z.1) fun a =>
  Cost.bind (peek z.2.2.2) fun b =>
  select (z,a,b.1)

theorem takeStatic_checked : Checked Bit takeStatic := by certify_cost [advance_checked]
theorem takeDynamic_checked : Checked Bit takeDynamic := by certify_cost [pop_checked]

theorem select_checked : Checked Bit select := by
  certify_cost [prefer_expr,takeStatic_checked,takeDynamic_checked]

theorem pick_checked : Checked Bit pick := by certify_cost [look_expr,peek_expr,select_checked]

variable {w : Row}

def make (w : Row) (t : ℕ) (q : Queue) : Pad := (w,t,q)
def delete (q : Queue) := (pop q).1.1

theorem takeStatic_eq (w : Row) (t : ℕ) (q : Queue) (x : ℕ) :
    takeStatic (make w t q,x) = ((make (advance w).1 t q,x),3) := rfl

theorem takeDynamic_eq (w : Row) (t : ℕ) (q : Queue) :
    takeDynamic (make w t q) = ((make w t (delete q),first q),(pop q).2+3) := rfl

theorem pick_eq (h : Stays w l) (t : ℕ) (q : Queue) :
    let z := select (make w t q,value l,front q)
    pick (make w t q) = (z.1,1+(1+z.2+1)+1) := by
  simp only [pick,make,Cost.bind,h.look]
  rfl

theorem empty (h : Stays w []) (z : front q = 0) (t : ℕ) :
    pick (make w t q) = ((make w t q,0),8) := by
  rw [pick_eq h]
  simp only [select,Cost.branch,Cost.eq,ret,value,List.head?_nil,Option.getD_none,z,decide_true,ite_true]

end GMP.Search.Deck

/-!
# Bounds for the two branches of the merged queue
-/

namespace GMP.Search.Deck

open GMP.Cost GMP.Queries.Digit Tournament

variable {n t i x y r b d c : ℕ} {q : Queue} {s s' : Multiset ℕ} {l : List ℕ}
   {v : Array ℕ} {f : Tournament.Names} {a : ℕ}

variable {w : Row}

attribute [local irreducible] takeStatic takeDynamic prefer

theorem chooseList (h : Stays w (x::l)) (p : x ≠ 0)
    (m : front q = 0 ∨ x < front q) (t : ℕ) :
    ∃ c, pick (make w t q) = ((make (advance w).1 t q,x),c) ∧ c ≤ 13 := by
  have z := (prefer_spec x (front q)).mpr m
  have u := prefer_cost x (front q)
  refine ⟨1+(1+(1+((prefer (x,front q)).2+3+1)+1)+1)+1,?_,by omega⟩
  rw [pick_eq h]
  simp only [select,Cost.branch,Cost.eq,value,List.head?_cons,Option.getD_some,p,z,
    decide_false,Bool.false_eq_true,ite_false,ite_true,takeStatic_eq]

theorem chooseHeap (h : Stays w l) (p : 0 < front q)
    (m : value l = 0 ∨ front q ≤ value l) (t : ℕ) :
    ∃ c, pick (make w t q) = ((make w t (delete q),first q),c) ∧ c ≤ (pop q).2+13 := by
  by_cases k : value l = 0
  · refine ⟨1+(1+(1+(1+((pop q).2+3)+1)+1)+1)+1,?_,by omega⟩
    rw [pick_eq h]
    simp only [select,Cost.branch,Cost.eq,k,p.ne',decide_false,decide_true,
      Bool.false_eq_true,ite_false,ite_true,takeDynamic_eq]
  have n := m.resolve_left k
  have z := mt (prefer_spec (value l) (front q)).mp
    (not_or_intro p.ne' (Nat.not_lt.mpr n))
  have g := prefer_cost (value l) (front q)
  refine ⟨1+(1+(1+((prefer (value l,front q)).2+((pop q).2+3)+1)+1)+1)+1,?_,by omega⟩
  rw [pick_eq h]
  simp only [select,Cost.branch,Cost.eq,k,z,decide_false,Bool.false_eq_true,ite_false,takeDynamic_eq]

end GMP.Search.Deck

