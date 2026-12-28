import GMP.Time.Search.BagQueue
import GMP.Time.Search.Stepped

/-!
# Building a comparison queue from arbitrary scalar keys
-/

namespace GMP.Search.Tournament

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Structures.Generation

abbrev Feed := (ℕ × Array ℕ) × Queue

def addOne (z : ℕ × Feed) : Run Feed :=
  Cost.bind (Cost.read z.2.1.2 z.1 0) fun x =>
  Cost.bind (Cost.add x 1) fun y =>
  Cost.frame update (z.2.1,z.2.2,z.1,y)

def feed (p : Feed) : Run (ℕ × Queue) :=
  Cost.bind (Cost.loop p.1.1 (fun i w => addOne (i,w)) p) fun u => ret (u.1.1,u.2)

def batch (a : Array ℕ) : Run (ℕ × Queue) :=
  Cost.bind (Cost.size a) fun n =>
  Cost.bind (Cost.frame fresh ((n,a),n)) feed

def takeMin (v : Queue × ℕ) : Run (Queue × ℕ) :=
  Cost.bind (pop v.1) fun z =>
  Cost.bind (Cost.sub z.2.1 1) fun x => ret (z.1,x)

def extract := fill takeMin 0

def sort (a : Array ℕ) : Run (Array ℕ) :=
  Cost.bind (batch a) fun p =>
  Cost.bind (extract p) fun r => ret r.2

theorem addOne_checked : Checked Bit addOne := by certify_cost [update_checked]
theorem feed_checked : Checked Bit feed := by certify_cost [addOne_checked]
theorem batch_checked : Checked Bit batch := by certify_cost [fresh_checked,feed_checked]
theorem takeMin_checked : Checked Bit takeMin := by certify_cost [pop_checked]
theorem extract_checked : Checked Bit extract := fill_checked .index takeMin_checked _
theorem sort_checked : Checked Bit sort := by certify_cost [batch_checked,extract_checked]

variable {n t i j x : ℕ} {f : Names} {q : Queue} {s : Multiset ℕ} {a : Array ℕ}

theorem addOne_spec (h : Holds a.size i q ↑(a.toList.take i)) (hi : i < a.size) :
    let z := addOne (i,(a.size,a),q)
    z.1.1 = (a.size,a) ∧ Holds a.size (i+1) z.1.2 ↑(a.toList.take (i+1)) ∧
      z.2 ≤ 13+20*Time.width a.size := by
  obtain ⟨ok,bill⟩ := h.snoc hi (load a i)
  rw [take_succ hi,← Multiset.coe_add,Multiset.coe_singleton]
  simp only [addOne,Cost.bind,Cost.read,Cost.add,Cost.frame]
  unfold load at bill
  exact ⟨trivial,ok,by omega⟩

theorem feed_spec (h : Holds a.size 0 q 0) :
    let z := feed ((a.size,a),q)
    z.1.1 = a.size ∧ Holds a.size a.size z.1.2 ↑a.toList ∧
      z.2 ≤ 2+a.size*(15+20*Time.width a.size) := by
  let P := fun i (p : Feed) => p.1 = (a.size,a) ∧ Holds a.size i p.2 ↑(a.toList.take i)
  have initial : P 0 ((a.size,a),q) := ⟨rfl,by simpa using h⟩
  have step (i) (hi : i < a.size) (p) (now : P i p) :
      P (i+1) (addOne (i,p)).1 ∧ (addOne (i,p)).2 ≤ 13+20*Time.width a.size := by
    obtain ⟨env,q⟩ := p
    obtain ⟨eq,h⟩ := now
    change env = _ at eq
    subst env
    obtain ⟨a,b,c⟩ := addOne_spec h hi
    exact ⟨⟨a,b⟩,c⟩
  obtain ⟨last,price⟩ := loop_bound (body := fun i p => addOne (i,p)) P initial step
  obtain ⟨eq,ok⟩ := last
  rw [show a.toList.take a.size = a.toList by simp] at ok
  rw [show 13+20*Time.width a.size+2 = 15+20*Time.width a.size by omega] at price
  simp only [feed,Cost.bind,ret]
  exact ⟨congrArg _ eq,ok,by omega⟩

theorem batch_spec (a : Array ℕ) :
    (batch a).1.1 = a.size ∧ Holds a.size a.size (batch a).1.2 ↑a.toList ∧
      (batch a).2 ≤ 25+a.size*(52+20*Time.width a.size) := by
  obtain ⟨eq,ok,price⟩ := feed_spec (a := a) (empty_holds a.size)
  have := (fresh_spec a.size).2
  simp only [batch,Cost.bind,Cost.size,Cost.frame]
  refine ⟨eq,ok,?_⟩
  ring_nf at price ⊢
  omega

end GMP.Search.Tournament

