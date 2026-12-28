import GMP.Flat.Cells

/-! # Scalar expressions whose specified cost is exactly the trace length -/

namespace GMP.Flat

open GMP.Execution GMP.Execution.ScalarTrace GMP.Cost

structure Formula (F : Type) [Field F] [DecidableEq F] {X Y : Type} (p : X → Run Y) where
  term : ScalarTerm F X Y
  correct : ∀ x, erase (term.eval x) = p x

namespace Formula

variable {F X Y Z : Type} [Field F] [DecidableEq F]

def value {p : X → Y} (d : Format F false Y) (v : Borrow F p) :
    Formula F (fun x => ret (p x)) :=
  ⟨.value d v.view,fun x => by rw [ScalarTerm.eval,v.correct]; rfl⟩

def idx {op : ℕ → ℕ → Run Y} {p q : X → ℕ} (o : Binary op)
    (a : Borrow F p) (b : Borrow F q) : Formula F (fun x => op (p x) (q x)) :=
  ⟨.idx o.op a.view b.view,fun x => by rw [ScalarTerm.eval,a.correct,b.correct,o.correct]⟩

def neg {p : X → Bool} (a : Borrow F p) : Formula F (fun x => Cost.neg (p x)) :=
  ⟨.neg a.view,fun x => by rw [ScalarTerm.eval,a.correct]; rfl⟩

def conj {p q : X → Bool} (a : Borrow F p) (b : Borrow F q) :
    Formula F (fun x => Cost.conj (p x) (q x)) :=
  ⟨.conj a.view b.view,fun x => by rw [ScalarTerm.eval,a.correct,b.correct]; rfl⟩

def disj {p q : X → Bool} (a : Borrow F p) (b : Borrow F q) :
    Formula F (fun x => Cost.disj (p x) (q x)) :=
  ⟨.disj a.view b.view,fun x => by rw [ScalarTerm.eval,a.correct,b.correct]; rfl⟩

def read {p : X → Array Y} {i : X → ℕ} {d : X → Y}
    (s : Single F Y) (a : Borrow F p) (b : Borrow F i) (c : Borrow F d) :
    Formula F (fun x => Cost.read (p x) (i x) (d x)) :=
  ⟨.read s.format a.view b.view c.view,fun x => by
    rw [ScalarTerm.eval,a.correct,b.correct,c.correct,s.access]; rfl⟩

def size {p : X → Array Y} (a : Borrow F p) :
    Formula F (fun x => Cost.size (p x)) :=
  ⟨.size a.view,fun x => by rw [ScalarTerm.eval,a.correct]; rfl⟩

def branch {b : X → Run Bool} {p q : X → Run Y}
    (h : Formula F b) (a : Formula F p) (c : Formula F q) :
    Formula F (fun x => Cost.branch (b x) (fun _ => p x) (fun _ => q x)) :=
  ⟨.branch h.term a.term c.term,fun x => by
    simp only [ScalarTerm.eval,erase_choose,h.correct,a.correct,c.correct]⟩

def bind {p : X → Run Y} {q : X × Y → Run Z} (a : Formula F p) (b : Formula F q) :
    Formula F (fun x => Cost.bind (p x) (fun y => q (x,y))) :=
  ⟨.bind a.term b.term,fun x => by simp only [ScalarTerm.eval,erase_join,a.correct,b.correct]⟩

def input {p : X → Y} {q : Y → Run Z} (a : Borrow F p) (b : Formula F q) :
    Formula F (fun x => q (p x)) :=
  ⟨.input a.view b.term,fun x => by rw [ScalarTerm.eval,a.correct,b.correct]⟩

end Formula

end GMP.Flat
