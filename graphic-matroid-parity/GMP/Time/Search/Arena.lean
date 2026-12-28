import GMP.Structures.Auto
import GMP.Graphic.Pivot

/-!
# A flat family of append-only vectors

Each header specifies the offset, length and capacity of its vector.
When the capacity c fills, reserve 2c+1 cells at the end of the
shared scalar array and copy the c entries. The extra cells may
contain anything until used. Both lookups and length queries are
read-only scalar expressions.
-/

namespace GMP.Search.Arena

open GMP.Cost GMP.Graphic

abbrev Cell := ℕ × ℕ × ℕ
abbrev Store := Array Cell × Array ℕ

def header (s : Store) (i : ℕ) : Cell := s.1[i]?.getD (0,0,0)

def base (s : Store) (i : ℕ) := (header s i).1
def count (s : Store) (i : ℕ) := (header s i).2.1
def cap (s : Store) (i : ℕ) := (header s i).2.2

def record (s : Store) (i j : ℕ) := s.2[base s i+j]?.getD 0

def empty (n : ℕ) : Run Store :=
  Cost.bind (Cost.alloc n ((0,0,0) : Cell)) fun a =>
  Cost.extend a 0 0

theorem empty_checked : Checked Bit empty := by certify_cost

theorem empty_eq (n : ℕ) : empty n = ((Array.replicate n (0,0,0),#[]),3 + 3*n) := by
  simp only [empty,Cost.bind,Cost.alloc,Cost.extend,Array.replicate_zero,Prod.mk.injEq,true_and]
  omega

def sizeAt (w : Store × ℕ) : Run ℕ :=
  Cost.bind (Cost.read w.1.1 w.2 (0,0,0)) fun r => ret r.2.1

def atIndex (w : Store × ℕ × ℕ) : Run ℕ :=
  Cost.bind (Cost.read w.1.1 w.2.1 (0,0,0)) fun r =>
  Cost.bind (Cost.add r.1 w.2.2) fun j => Cost.read w.1.2 j 0

theorem size_checked : Expr Bit sizeAt := by certify_cost

theorem read_checked : Expr Bit atIndex := by certify_cost

theorem size_eq (s : Store) (i : ℕ) : sizeAt (s,i) = (count s i,2) := rfl

theorem read_eq (s : Store) (i j : ℕ) : atIndex (s,i,j) = (record s i j,5) := rfl

abbrev Block := (ℕ × ℕ) × Array ℕ

def duplicate (v : ℕ × Block) : Run Block :=
  Cost.bind (Cost.add v.2.1.1 v.1) fun j =>
  Cost.bind (Cost.read v.2.2 j 0) fun x =>
  Cost.frame Cost.appendCell (v.2.1,v.2.2,x)

theorem push_checked : Checked Bit (Cost.appendCell (Y := ℕ)) := .appendCell (.scalar .index)

theorem duplicate_checked : Checked Bit duplicate := by certify_cost [push_checked]

def relocate (w : Block) : Run Block :=
  Cost.loop w.1.2 (fun i z => duplicate (i,z)) w

theorem relocate_checked : Checked Bit relocate := by certify_cost [duplicate_checked]

def grown (a : Array ℕ) (b : ℕ) : ℕ → Array ℕ
  | 0 => a
  | j+1 => (grown a b j).push ((grown a b j)[b+j]?.getD 0)

theorem copy_eq (n b u : ℕ) (a : Array ℕ) :
    Cost.loop n (fun i z => duplicate (i,z)) ((b,u),a) = (((b,u),grown a b n),1 + 10*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Cost.loop_succ,ih]
    simp only [duplicate,Cost.bind,Cost.add,Cost.read,Cost.frame,Cost.appendCell,
      grown,Prod.mk.injEq,true_and]
    omega

theorem relocate_eq (n b : ℕ) (a : Array ℕ) :
    relocate ((b,n),a) = (((b,n),grown a b n),1 + 10*n) := copy_eq n b n a

theorem grown_size (a : Array ℕ) (b n : ℕ) : (grown a b n).size = a.size+n := by
  induction n <;> simp_all [grown,Nat.add_assoc]

theorem grown_keep (a : Array ℕ) (b n j : ℕ) (lt : j < a.size) :
    (grown a b n)[j]? = a[j]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : j < (grown a b n).size := by rw [grown_size]; omega
    rw [grown,Array.getElem?_push_lt h,← Array.getElem?_eq_getElem h,ih]

theorem grown_copy (a : Array ℕ) (b n j : ℕ) (src : b+j < a.size) (lt : j < n) :
    (grown a b n)[a.size+j]? = a[b+j]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [grown]
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with le|eq
    · have h : a.size+j < (grown a b n).size := by rw [grown_size]; omega
      rw [Array.getElem?_push_lt h,← Array.getElem?_eq_getElem h,ih le]
    subst j
    rw [← grown_size a b n,Array.getElem?_push_size,grown_keep a b n _ src]
    simp [src]

end GMP.Search.Arena
