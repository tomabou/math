import GMP.Near.Union.Expand

/-!
# An explicit chain of pending actions

A pointer is a one-based cell number. Popping changes the pointer,
and pushing appends new cells. Only the new cells are written, so
the proof of the chain below them is unchanged.
-/

namespace GMP.Near.Union

open GMP.Cluster GMP.Cost GMP.Queries.Digit

abbrev Record := ℕ × Action
abbrev Buffer := Array Record
abbrev Three := Record × Record × Record

def peek (b : Buffer) (p : ℕ) := b[p-1]?.getD (0,visit 0)

def tasks (g : Graph) (u ptr n : ℕ) : Three :=
  ((ptr,close u),(n+1,visit (children g u).2),n+2,visit (children g u).1)

def push (b : Buffer) (a : Three) := ((b.push a.1).push a.2.1).push a.2.2

def insert (v : Buffer × Three) :=
  Cost.bind (appendCell (v.1,v.2.1)) fun b =>
  Cost.bind (appendCell (b,v.2.2.1)) fun d =>
  appendCell (d,v.2.2.2)

theorem record (F : Type) : Scalar F Record := .pair .index (.pair .bit .index)

theorem checkedInsert {F : Type} [Field F] [DecidableEq F] : Checked F insert := by
  have add : Checked F (appendCell (Y := Record)) := .appendCell (.scalar (record F))
  have a : Move F (fun v : Buffer × Three => (v.2.2,v.1,v.2.1)) := by certify_cost
  have b : Move F (fun v : (Record × Record) × Buffer => (v.1.2,v.2,v.1.1)) := by certify_cost
  exact .pipe (.input a (.frame add)) (.pipe (.input b (.frame add)) (.input .swap add))

theorem insert_eq (b : Buffer) (a : Three) : insert (b,a) = (push b a,14) := rfl

inductive Stack (b : Buffer) : ℕ → Work → Prop
  | nil : Stack b 0 []
  | cons {ptr parent : ℕ} {x : Action} {p : Work} :
      0 < ptr → ptr ≤ b.size → peek b ptr = (parent,x) →
      Stack b parent p → Stack b ptr (x::p)

variable {b : Buffer} {p : Work} {ptr : ℕ} {x : Action}

theorem Stack.empty (h : Stack b ptr p) : ptr = 0 ↔ p = [] := by
  cases h with
  | nil => simp
  | cons nz _ _ _ => exact iff_of_false (Nat.ne_of_gt nz) (List.cons_ne_nil _ _)

theorem Stack.top (h : Stack b ptr (x::p)) : (peek b ptr).2 = x ∧ Stack b (peek b ptr).1 p := by
  cases h with
  | cons _ _ eq h => rw [eq]; exact ⟨rfl,h⟩

theorem Stack.preserve (h : Stack b ptr p) (v : Record) : Stack (b.push v) ptr p := by
  induction h with
  | nil => exact .nil
  | cons nz size eq _ ih =>
    refine .cons nz (by rw [Array.size_push]; omega) ?_ ih
    rw [peek,Array.getElem?_push_lt (by omega)]
    rw [peek,Array.getElem?_eq_getElem (by omega)] at eq
    exact eq

theorem Stack.push (h : Stack b ptr p) (u : Action) :
    Stack (b.push (ptr,u)) (b.size+1) (u::p) := by
  refine .cons (Nat.succ_pos _) (by rw [Array.size_push]) ?_ (h.preserve _)
  simp [peek]

theorem Stack.fork (h : Stack b ptr p) (g : Graph) (u : ℕ) :
    Stack (Union.push b (tasks g u ptr b.size)) (b.size+3) (Union.fork g u p) := by
  have a := h.push (close u)
  have r := a.push (visit (children g u).2)
  have l := r.push (visit (children g u).1)
  simp only [Array.size_push] at l
  exact l

end GMP.Near.Union
