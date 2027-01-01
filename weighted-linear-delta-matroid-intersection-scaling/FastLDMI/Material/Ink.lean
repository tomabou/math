import FastLDMI.Sweep

/-!
# Timed scalar additions during materialization

An ink entry records one alternating pair. It performs exactly two
scalar increments, including coincident indices. The arrays below
are temporary workspaces, updated in place after the initial copy.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

structure Ink (K : Type) (n : ℕ) where
  i : Fin n
  j : Fin n
  c : K

def inc (A : Sq K n) (i j : Fin n) (c : K) : Sq K n :=
  of (Function.update A i (Function.update (A i) j (A i j+c)))

def paint (A : Sq K n) (w : Ink K n) := inc (inc A w.i w.j w.c) w.j w.i (-w.c)

def amount (w : Ink K n) (i j : Fin n) :=
  (if i=w.i ∧ j=w.j then w.c else 0) - (if i=w.j ∧ j=w.i then w.c else 0)

theorem inc_eq (A : Sq K n) (i j : Fin n) (c : K) (x y : Fin n) :
    inc A i j c x y = A x y + (if x=i ∧ y=j then c else 0) := by
  by_cases a : x=i <;> by_cases b : y=j <;> simp [inc,Function.update,a,b]

theorem paint_eq (A : Sq K n) (w : Ink K n) (x y : Fin n) :
    paint A w x y = A x y + amount w x y := by
  rw [paint,inc_eq,inc_eq,amount,sub_eq_add_neg,add_assoc]
  split_ifs <;> simp

theorem paint_add (A B : Sq K n) (w : Ink K n) : paint (A+B) w = paint A w+B := by
  ext i j
  rw [paint_eq,add_apply,add_apply,paint_eq,add_right_comm]

theorem paint_alt (a : Alt A) (w : Ink K n) : Alt (paint A w) := by
  constructor
  · intro i
    simp [paint_eq,a.diag,amount,and_comm]
  · intro i j
    simp only [paint_eq,a.skew i j,amount,show (j=w.i ∧ i=w.j) ↔ (i=w.j ∧ j=w.i) from and_comm,
      show (j=w.j ∧ i=w.i) ↔ (i=w.i ∧ j=w.j) from and_comm]
    ring

def fill (A : Sq K n) (ws : List (Ink K n)) := ws.foldl paint A

theorem fill_add (A B : Sq K n) (ws : List (Ink K n)) :
    fill (A+B) ws = fill A ws + B := by
  induction ws generalizing A with
  | nil => rfl
  | cons w ws ih =>
    change fill (paint (A+B) w) ws = fill (paint A w) ws+B
    rw [paint_add,ih]

theorem fill_alt (a : Alt A) (ws : List (Ink K n)) : Alt (fill A ws) := by
  induction ws generalizing A with
  | nil => exact a
  | cons w ws ih => exact ih (paint_alt a w)

def addCell (A : Sq K n) (i j : Fin n) (c : K) : Result (Sq K n) :=
  ⟨inc A i j c,2+2+1+1+2+2⟩

def writes (A : Sq K n) : List (Ink K n) → Result (Sq K n)
  | [] => ⟨A,1+1⟩
  | w::ws =>
    let t := addCell A w.i w.j w.c
    let z := addCell t.value w.j w.i (-w.c)
    let y := writes z.value ws
    ⟨y.value,1+1+1+3+1+t.cost+1+1+z.cost+1+y.cost⟩

theorem writes_eq (A : Sq K n) (ws : List (Ink K n)) :
    writes A ws = ⟨fill A ws,2+30*ws.length⟩ := by
  induction ws generalizing A with
  | nil => rfl
  | cons w ws ih =>
    simp only [writes,ih,addCell,List.length_cons]
    congr 1
    omega

end
end FastLDMI.Material
