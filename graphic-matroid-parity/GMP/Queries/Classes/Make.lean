import GMP.Queries.Classes.Rows

/-!
# Computing one registration from one slot and color
-/

namespace GMP.Queries.Classes

open GMP.Cost Keys.Index
open GMP.Structures.Mutations
open Anchor (Item)
open Keys (Bit)

abbrev Info (R : Type) := ℕ × Duo R × Row ℕ
abbrev Message (R : Type) := Bool × Info R

variable {R S : Type} {i b : ℕ} {x : Row ℕ} {d : Duo R}

def pick (x : ℕ × Duo R) : Run R :=
  Cost.bind (Cost.mod x.1 2) fun i =>
  branch (Cost.eq i 0) (fun _ => ret x.2.2.1) (fun _ => ret x.2.2.2)

theorem pick_expr (c : Scalar Bit R) : Expr Bit (pick (R := R)) := by certify_cost

theorem pick_eq (i : ℕ) (d : Duo R) : pick (i,d) = (side d i,4) := by
  by_cases h : i%2 = 0 <;> simp [pick,Cost.bind,Cost.mod,Cost.eq,branch,side,ret,h]

def make (s : ℕ × Info R) : Run (Row (Item R)) :=
  Cost.bind (Cost.div s.1 2) fun j =>
  Cost.bind (digit (s.2.2.2.2,j)) fun y =>
  Cost.bind (Cost.mul j 2) fun f =>
  Cost.bind (Cost.add f y) fun a =>
  Cost.bind (Cost.mul 2 s.2.1) fun n =>
  Cost.bind (Cost.mul s.2.2.1.1 n) fun u =>
  Cost.bind (Cost.add u a) fun c =>
  Cost.bind (Cost.mul s.2.2.2.1 n) fun v =>
  Cost.bind (Cost.add v s.1) fun i =>
  Cost.bind (pick (s.1,s.2.2.1)) fun r => ret (i,c,r)

theorem make_checked (c : Scalar Bit R) : Checked Bit (make (R := R)) := by
  certify_cost [digit_checked,pick_expr c]

theorem make_eq (i b : ℕ) (d : Duo R) (x : Row ℕ) :
    make (i,b,d,x) = (send b d x i,29+4*(i/2/2)) := by
  simp only [make,Cost.bind,Cost.div,Cost.mul,Cost.add,ret,digit_eq,pick_eq,Prod.mk.injEq]
  exact ⟨rfl,by omega⟩

variable {p : Handler (Row (Item R)) S}

def step (p : Handler (Row (Item R)) S) (i : ℕ) (s : Message R × S) :=
  Cost.bind (make (i,s.1.2)) fun r => frame p (s.1,s.2,s.1.1,r)

def apply (p : Handler (Row (Item R)) S) (s : Message R × S) : Run S :=
  Cost.bind (Cost.mul 2 s.1.2.1) fun n =>
  let v := loop n (fun i => frame (step p i)) (n,s)
  (v.1.2.2,v.2)

theorem step_checked (a : Scalar Bit R) (h : Checked Bit p) :
    Checked Bit (fun s : ℕ × Message R × S => step p s.1 s.2) := by
  certify_cost [make_checked a]

theorem apply_checked (a : Scalar Bit R) (h : Checked Bit p) :
    Checked Bit (apply p) := by
  have b : Checked Bit (fun s : ℕ × ℕ × Message R × S =>
      frame (step p s.1) s.2) := by
    have f := Checked.frame (W := ℕ) (step_checked a h)
    have v : Move Bit (fun x : ℕ × ℕ × Message R × S => (x.2.1,x.1,x.2.2)) :=
      by certify_cost
    have u := Checked.input v f
    exact u
  have chk := Checked.loop (F := Bit) (n := fun x : ℕ × Message R × S => x.1) (.fst .arg) b
  have u := Checked.output chk (Move.comp .snd .snd)
  have m := Checked.input Move.swap u
  have f : Expr Bit (fun s : Message R × S => Cost.mul 2 s.1.2.1) := by certify_cost
  have q := Checked.bind f m
  exact q

end GMP.Queries.Classes
