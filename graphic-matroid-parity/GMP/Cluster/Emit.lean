import GMP.Cluster.Queue

/-!
# Scalar queue operations for expanding the rooted forest
-/

namespace GMP.Cluster.Comb

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Request := ℕ × Entry
abbrev Work := Request × Request

def put (z : Request × Book) :=
  branch (Cost.lt z.1.1 z.1.2.2)
    (fun _ => Cost.write z.2 z.1.1 z.1.2) (fun _ => ret z.2)

def place (z : Work × Book) :=
  Cost.bind (frame put (z.1.2,z.1.1,z.2)) put

def start (n : ℕ) :=
  Cost.bind (alloc n (0,0)) fun t =>
  put ((0,2,n),t)

def requests (a : Array ℕ) (i : ℕ) (t : Book) :=
  Cost.bind (Cost.read a i 0) fun r =>
  Cost.bind (Cost.read t i (0,0)) fun info =>
  Cost.bind (Cost.add i 1) fun k =>
  Cost.bind (Cost.mul 2 i) fun both =>
  Cost.bind (Cost.add both 3) fun x =>
  Cost.bind (Cost.add both 4) fun y =>
  ret ((k,y,r),(r,x,info.2))

def next (a : Array ℕ) (i : ℕ) (t : Book) :=
  Cost.bind (requests a i t) fun w =>
  place (w,t)

def expand (d : ℕ × Array ℕ) :=
  Cost.bind (start d.1) fun t =>
  loop d.1 (next d.2) t

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem checkedPut : Checked F put := by certify_cost

theorem checkedPlace : Checked F place := by
  have mv : Move F (fun z : Work × Book => (z.1.2,z.1.1,z.2)) := by certify_cost
  have proof := Checked.input mv (Checked.pipe (Checked.frame (checkedPut (F := F))) checkedPut)
  exact proof

theorem checkedStart : Checked F (fun i => keep i (start i)) := by
  have init := Checked.extend (X := ℕ) (F := F) (.pair .index .index)
    .arg (.lit (.pair .index .index) (0,0))
  have mv : Move F (fun z : ℕ × Book => (z.1,(0,2,z.1),z.2)) := by certify_cost
  exact .pipe init (.input mv (.frame checkedPut))

theorem checkedNext : Checked F (fun z : ℕ × (ℕ × Array ℕ) × Book =>
    keep z.2.1 (next z.2.1.2 z.1 z.2.2)) := by
  unfold next
  apply letKeep
  · certify_cost
  have mv : Move F (fun z : (ℕ × (ℕ × Array ℕ) × Book) × Work =>
      (z.1.2.1,z.2,z.1.2.2)) := by certify_cost
  exact .input mv (.frame checkedPlace)

theorem checkedExpand : Checked F (fun d => keep d (expand d)) := by
  have sweep := checkedLoop (n := fun z : ℕ × Array ℕ => z.1)
    (body := fun i z => next z.2 i) (.fst .arg) (checkedNext (F := F))
  have mv : Move F (fun z : ℕ × Array ℕ => (z,z.1)) := by certify_cost
  have mk := Checked.input mv (Checked.frame (checkedStart (F := F)))
  exact .pipe (.output mk (.split .arg .snd)) sweep

end Syntax

def set (t : Book) (r : Request) :=
  if r.1 < r.2.2 then t.setIfInBounds r.1 r.2 else t

theorem put_spec (t : Book) (r : Request) :
    (put (r,t)).1 = set t r ∧ (put (r,t)).2 ≤ 3 := by
  by_cases h : r.1 < r.2.2 <;> simp [put,branch,Cost.lt,Cost.write,ret,h,set]

theorem set_size (t : Book) (r : Request) : (set t r).size = t.size := by
  unfold set
  split <;> simp

theorem set_eq (t : Book) (r : Request) (lim : r.2.2 ≤ t.size) (j : ℕ) :
    ticket (set t r) j = if r.1 < r.2.2 ∧ r.1 = j then r.2 else ticket t j := by
  by_cases h : r.1 < r.2.2
  · simp [set,h,ticket_store t _ _ _ (h.trans_le lim)]
  simp [set,h]

def left (a : Array ℕ) (i : ℕ) : Request := (i+1,oldId i,load a i)
def right (a : Array ℕ) (t : Book) (i : ℕ) : Request := (load a i,branchId i,stop t i)
def emit (a : Array ℕ) (i : ℕ) (t : Book) := set (set t (left a i)) (right a t i)

theorem requests_eq (a : Array ℕ) (i : ℕ) (t : Book) :
    requests a i t = ((left a i,right a t i),12) := rfl

theorem next_spec (a : Array ℕ) (i : ℕ) (t : Book) :
    (next a i t).1 = emit a i t ∧ (next a i t).2 ≤ 20 := by
  obtain ⟨l,cl⟩ := put_spec t (left a i)
  obtain ⟨r,cr⟩ := put_spec (set t (left a i)) (right a t i)
  simp only [next,requests_eq,place,frame,Cost.bind,l,r,emit]
  exact ⟨trivial,by omega⟩

theorem start_spec (n : ℕ) : (start n).1 = set (Array.replicate n (0,0)) (0,2,n) ∧
    (start n).2 ≤ 5 + 3*n := by
  obtain ⟨eq,c⟩ := put_spec (Array.replicate n (0,0)) (0,2,n)
  exact ⟨eq,by simp only [start,Cost.bind,alloc]; omega⟩

end GMP.Cluster.Comb
