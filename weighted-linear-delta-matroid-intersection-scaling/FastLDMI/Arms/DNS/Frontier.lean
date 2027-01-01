import FastLDMI.Arms.DNS.Sources
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Sparse frontiers of proposed predecessor edges

A proposal (i,j) visited at depth d means that i has already been
assigned depth d-1 and j is an adjacent axis. Duplicates are allowed.
The first proposal to reach each axis fixes its parent permanently.
-/

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}
variable {root : V → Bool} {F H : V → Stamp V} {v : V}
variable {N : V → List V}
variable {c d r : List (V × V)}


def outgoing (i : V) : List V → List (V × V) → Measured (List (V × V))
  | [],r => ⟨r,steps [.read,.jump,.read,.write]⟩
  | x :: l,r =>
    let y := outgoing i l r
    ⟨(i,x) :: y.result,y.time+
      steps [.read,.jump,.read,.jump,.read,.read,.read,.write,.write,.write,.write,.write]⟩

theorem outgoing_mem (i : V) (l : List V) (r : List (V × V)) (x y : V) :
    (x,y) ∈ (outgoing i l r).result ↔ x = i ∧ y ∈ l ∨ (x,y) ∈ r := by
  induction l with
  | nil => simp [outgoing]
  | cons z l ih =>
    simp only [outgoing,List.mem_cons,Prod.mk.injEq,ih]
    tauto

omit [DecidableEq V] in
theorem outgoing_size (i : V) (l : List V) (r : List (V × V)) :
    (outgoing i l r).result.length = l.length+r.length := by
  induction l <;> simp [outgoing, *]
  omega

omit [DecidableEq V] in
theorem outgoing_time (i : V) (l : List V) (r : List (V × V)) :
    (outgoing i l r).time = 4+12*l.length := by
  induction l <;> simp [outgoing,steps, *]
  omega

def incoming (root : V → Bool) (i : V) : List V → List (V × V) → Measured (List (V × V))
  | [],r => ⟨r,steps [.read,.jump,.read,.write]⟩
  | x :: l,r =>
    let y := incoming root i l r
    ⟨if root x then (x,i) :: y.result else y.result,
      y.time+steps [.read,.jump,.read,.jump,.read,.read,.jump,.read,
        .read,.read,.write,.write,.write,.write,.write]⟩

theorem incoming_mem (root : V → Bool) (i : V) (l : List V) (r : List (V × V)) (x y : V) :
    (x,y) ∈ (incoming root i l r).result ↔
      x ∈ l ∧ root x = true ∧ y = i ∨ (x,y) ∈ r := by
  induction l with
  | nil => simp [incoming]
  | cons z l ih =>
    rw [incoming]
    by_cases e : x = z
    · subst x;cases h : root z <;> simp [h,ih];tauto
    cases h : root z <;> simp [e,ih]

omit [DecidableEq V] in
theorem incoming_size (root : V → Bool) (i : V) (l : List V) (r : List (V × V)) :
    (incoming root i l r).result.length ≤ l.length+r.length := by
  induction l with
  | nil => simp [incoming]
  | cons z l ih =>
    rw [incoming]
    split <;> simp only [List.length_cons] <;> omega

omit [DecidableEq V] in
theorem incoming_time (root : V → Bool) (i : V) (l : List V) (r : List (V × V)) :
    (incoming root i l r).time = 4+15*l.length := by
  induction l <;> simp [incoming,steps, *]
  omega

def openEdges (root : V → Bool) (N : V → List V) : List V → Measured (List (V × V))
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | i :: l =>
    let u := openEdges root N l
    if root i then ⟨u.result,u.time+steps [.read,.jump,.read,.jump,.read,.read,.jump,.write]⟩
    else
      let v := incoming root i (N i) u.result
      ⟨v.result,u.time+v.time+
        steps [.read,.jump,.read,.jump,.read,.read,.jump,.read,.read,.read,.jump,.write]⟩

theorem openEdges_mem (root : V → Bool) (N : V → List V) (l : List V) (x y : V) :
    (x,y) ∈ (openEdges root N l).result ↔
    y ∈ l ∧ root y = false ∧ x ∈ N y ∧ root x = true := by
  induction l with
  | nil => simp [openEdges]
  | cons i l ih =>
    rw [openEdges]
    by_cases w : y = i
    · subst y
      cases e : root i <;> simp [e,ih,incoming_mem]
    cases e : root i <;> simp [w,ih,incoming_mem]

omit [DecidableEq V] in
theorem Sparse.openEdges (g : Sparse h B s root N a) (p : ∀ i ∈ l, i ∈ s) :
    (DNS.openEdges root N l).result.length ≤ (3*a+1)*l.length ∧
      (DNS.openEdges root N l).time ≤ 3+(16+15*(3*a+1))*l.length := by
  induction l with
  | nil => simp [DNS.openEdges,steps]
  | cons i l ih =>
    obtain ⟨j,y⟩ := ih (fun x q => p x (List.mem_cons_of_mem _ q))
    rw [DNS.openEdges]
    cases e : root i with
    | true =>
      simp only [if_true,steps,List.length_cons,List.length_nil,Nat.mul_succ _ l.length]
      constructor <;> omega
    | false =>
      have z := g.bounded i (p i List.mem_cons_self) e
      have m := incoming_size root i (N i) (DNS.openEdges root N l).result
      simp only [Bool.false_eq_true,if_false,incoming_time,steps,List.length_cons,List.length_nil,
        Nat.mul_succ _ l.length]
      constructor <;> omega

end FastLDMI.Arms.DNS
