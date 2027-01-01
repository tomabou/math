import FastLDMI.Arms.Coordinates.Frame
import FastLDMI.Arms.Route.Marks

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar Dag Scalar

variable {I V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {f r : V → K} {A : I → Site V K} {D E : Finset I} {v : V}
    {n m b : ℕ}

/-! # Sparse lists and bounded scalar array initialization

A working subset is represented by its length and its list of physical
addresses in the fixed input order. Subsets are materialized by filtering
the current list. In particular `order` denotes the contents of a stored
list and never a fresh scan over the ambient array.
-/

def order (d : Axis V) (s : Finset V) := d.indices.filter (fun i => decide (i ∈ s))

section
omit [Fintype V]

@[simp] theorem mem_order : v ∈ order d s ↔ v ∈ s := by
  simp [order,d.contains]

theorem order_nodup (d : Axis V) (s : Finset V) : (order d s).Nodup :=
  d.nodup.filter _

@[simp] theorem order_set (d : Axis V) (s : Finset V) : (order d s).toFinset = s := by
  ext; simp

@[simp] theorem length_order (d : Axis V) (s : Finset V) :
    (order d s).length = s.card := by
  rw [← List.toFinset_card_of_nodup (order_nodup _ _),order_set]

theorem order_filter (d : Axis V) (m : t ⊆ s) :
    order d t = (order d s).filter (fun i => decide (i ∈ t)) := by
  unfold order
  rw [List.filter_filter]
  congr 1
  ext i; simp; exact fun q => m q

variable {A : Type}

def table : (n : ℕ) → (Fin n → Measured A) → Measured (Fin n → A)
  | 0,_ => ⟨Fin.elim0,steps [.read,.jump,.write]⟩
  | n+1,k =>
    let a := k 0
    let l := table n (fun i => k i.succ)
    ⟨Fin.cons (α := fun _ => A) a.result l.result,
      a.time+l.time+steps [.read,.jump,.read,.jump,.read,.add,.read,.write,.write]⟩

theorem table_result (k : Fin n → Measured A) :
    (table n k).result = fun i => (k i).result := by
  induction n with
  | zero => ext i;exact Fin.elim0 i
  | succ n ih =>
    funext i
    cases i using Fin.cases with
    | zero => simp [table]
    | succ i => simp [table,ih]

theorem table_time (k : Fin n → Measured A) :
    (table n k).time = 3 + 9*n + ∑ i, (k i).time := by
  induction n with
  | zero => simp [table,steps]
  | succ n ih =>
    rw [table,Fin.sum_univ_succ]
    simp only [ih,steps,List.length_cons,List.length_nil]
    omega

theorem table_bound (k : Fin n → Measured A) (a : ∀ i, (k i).time ≤ b) :
    (table n k).time ≤ 3 + (9+b)*n := by
  rw [table_time,add_mul,mul_comm b n,← add_assoc]
  exact Nat.add_le_add_left (by simpa using Finset.sum_le_sum (s := univ) (fun i _ => a i)) _

def compact : (l : List A) → Measured (Fin l.length → A)
  | [] => ⟨Fin.elim0,steps [.read,.jump,.write]⟩
  | v :: l =>
    let r := compact l
    ⟨Fin.cons (α := fun _ => A) v r.result,
      r.time+steps [.read,.jump,.read,.jump,.read,.write,.add,.write]⟩

theorem compact_result (l : List A) : (compact l).result = l.get := by
  induction l with
  | nil => ext i;exact Fin.elim0 i
  | cons a l ih =>
    funext i
    cases i using Fin.cases with
    | zero => simp [compact]
    | succ i => simp [compact,ih]

theorem compact_time (l : List A) : (compact l).time = 3 + 8*l.length := by
  induction l <;> simp [compact,steps, *]
  omega

def seek (x : V) : List V → Measured ℕ
  | [] => ⟨0,steps [.read,.jump,.write]⟩
  | y :: l =>
    if x = y then ⟨0,steps [.read,.jump,.read,.read,.jump,.write]⟩ else
    let r := seek x l
    ⟨r.result+1,r.time+steps [.read,.jump,.read,.read,.jump,.read,.jump,.read,.add,.write]⟩

theorem seek_result (x : V) (l : List V) : (seek x l).result = l.idxOf x := by
  induction l with
  | nil => simp [seek]
  | cons y l ih =>
    by_cases k : x = y
    · subst y; simp [seek]
    simp [seek,k,Ne.symm k,ih]

theorem seek_time (x : V) (l : List V) : (seek x l).time ≤ 3 + 10*l.length := by
  induction l with
  | nil => simp [seek,steps]
  | cons y l ih =>
    by_cases k : x = y <;> simp [seek,k,steps] <;> omega

end

end FastLDMI.Arms.Coordinates
