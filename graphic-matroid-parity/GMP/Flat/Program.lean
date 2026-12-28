import GMP.Flat.Expression

/-! # Exact executable witnesses for composition and iteration -/

namespace GMP.Flat

open GMP.Execution GMP.Execution.ScalarTrace GMP.Cost

structure Plan (F : Type) [Field F] [DecidableEq F] {X Y : Type} (p : X → Run Y) where
  code : Code F X Y
  correct : ∀ x, erase (code.eval x) = p x

namespace Plan

variable {F W X Y Z : Type} [Field F] [DecidableEq F]

def value {p : X → Y} (w : Wire F p) : Plan F (fun x => ret (p x)) :=
  ⟨.value w.move,fun x => by rw [Code.eval,w.correct]; rfl⟩

def input {p : X → Y} {q : Y → Run Z} (a : Wire F p) (b : Plan F q) :
    Plan F (fun x => q (p x)) :=
  ⟨.input a.move b.code,fun x => by rw [Code.eval,a.correct,b.correct]⟩

def output {p : X → Run Y} {q : Y → Z} (a : Plan F p) (b : Wire F q) :
    Plan F (fun x => (q (p x).1,(p x).2)) :=
  ⟨.output a.code b.move,fun x => by rw [Code.eval,erase_post,a.correct,b.correct]⟩

def frame {p : X → Run Y} (a : Plan F p) : Plan F (Cost.frame (W := W) p) :=
  ⟨.frame a.code,fun x => by simp only [Code.eval,erase_carry,a.correct]⟩

def branch {b : X → Run Bool} {p q : X → Run Y}
    (h : Formula F b) (a : Plan F p) (c : Plan F q) :
    Plan F (fun x => Cost.branch (b x) (fun _ => p x) (fun _ => q x)) :=
  ⟨.branch h.term a.code c.code,fun x => by
    simp only [Code.eval,erase_choose,h.correct,a.correct,c.correct]⟩

def bind {p : X → Run Y} {q : X × Y → Run Z} (a : Formula F p) (b : Plan F q) :
    Plan F (fun x => Cost.bind (p x) (fun y => q (x,y))) :=
  ⟨.bind a.term b.code,fun x => by simp only [Code.eval,erase_join,a.correct,b.correct]⟩

def pipe {p : X → Run Y} {q : Y → Run Z} (a : Plan F p) (b : Plan F q) :
    Plan F (fun x => Cost.bind (p x) q) :=
  ⟨.pipe a.code b.code,fun x => by simp only [Code.eval,erase_join,a.correct,b.correct]⟩

def alloc {n : X → ℕ} {v : X → Y} (d : Single F Y) (h : Borrow F n) (w : Borrow F v) :
    Plan F (fun x => Cost.alloc (n x) (v x)) :=
  ⟨.alloc d.format h.view w.view,fun x => by rw [Code.eval,d.rows,fill_eq,h.correct,w.correct]⟩

def extend {n : X → ℕ} {v : X → Y} (d : Single F Y) (h : Borrow F n) (w : Borrow F v) :
    Plan F (fun x => Cost.extend x (n x) (v x)) :=
  ⟨.extend d.format h.view w.view,fun x => by
    simp only [Code.eval,erase_post,d.rows,fill_eq,h.correct,w.correct,Cost.extend]⟩

def update {a : X → W × Array Y} {i : X → ℕ} {v : X → Y}
    (d : Single F Y) (b : Wire F a) (h : Borrow F i) (w : Borrow F v) :
    Plan F (fun x => Cost.edit (a x) (i x) (v x)) :=
  ⟨.update d.format b.move h.view w.view,fun x => by
    rw [Code.eval,b.correct,h.correct,w.correct,d.writes]; rfl⟩

def loop {n : X → ℕ} {body : ℕ × X → Run X} (h : Borrow F n) (b : Plan F body) :
    Plan F (fun x => Cost.loop (n x) (fun i s => body (i,s)) x) :=
  ⟨.loop h.view b.code,fun x => by
    simp only [Code.eval,h.correct,repeat_eq,b.correct,Cost.loop]⟩

end Plan

end GMP.Flat
