import FastLDMI.Blocking.Minor

/-! Subsets in the successive layers of a tower. Each intermediate
subset indexes the column endpoints on one side and the corresponding
row endpoints on the other side. -/

namespace FastLDMI.Blocking.Root.Shape
open Finset

variable {n : ℕ} {s : Shape n}

def Slice : {n : ℕ} → Shape n → Type
  | _,.base n => Finset (Fin n)
  | _,.step s n => s.Slice × Finset (Fin n)

def top : {n : ℕ} → (s : Shape n) → s.Slice → Finset (Fin n)
  | _,.base _,x => x
  | _,.step _ _,x => x.2

def terminals : {n : ℕ} → (s : Shape n) → s.Slice → ℕ
  | _,.base _,x => Finset.card x
  | _,.step s _,x => terminals s x.1

def blank : {n : ℕ} → (s : Shape n) → s.Slice
  | _,.base _ => (∅ : Finset _)
  | _,.step s _ => (s.blank,∅)

def join : {n : ℕ} → (s : Shape n) → s.Slice → s.Slice → s.Slice
  | _,.base n,x,y => @Union.union (Finset (Fin n)) _ x y
  | _,.step s _,x,y => (s.join x.1 y.1,x.2 ∪ y.2)

def Separate : {n : ℕ} → (s : Shape n) → s.Slice → s.Slice → Prop
  | _,.base n,x,y => @Disjoint (Finset (Fin n)) _ _ x y
  | _,.step s _,x,y => s.Separate x.1 y.1 ∧ Disjoint x.2 y.2

def pairSet (u : Duo n) : Finset (Fin n) := {u.1,u.2}

def take : {n : ℕ} → (s : Shape n) → Duo n → s.Path → s.Slice
  | _,.base _,u,_ => pairSet u
  | _,.step s _,u,a => (s.take a.2 a.1,pairSet u)

def used (s : Shape n) : List (Move s) → s.Slice
  | [] => s.blank
  | z::L => s.join (s.take z.1 z.2) (s.used L)

@[simp] theorem top_take (u : Duo n) (a : s.Path) : s.top (s.take u a) = pairSet u := by
  cases s <;> rfl

@[simp] theorem top_join (x y : s.Slice) : s.top (s.join x y) = s.top x ∪ s.top y := by
  cases s <;> rfl

@[simp] theorem top_blank (s : Shape n) : s.top s.blank = ∅ := by cases s <;> rfl

@[simp] theorem blank_join (x : s.Slice) : s.join s.blank x = x := by
  induction s with
  | base n => exact empty_union _
  | step s n ih => simp only [join,blank,ih,empty_union]; rfl

@[simp] theorem join_blank (x : s.Slice) : s.join x s.blank = x := by
  induction s with
  | base n => exact union_empty _
  | step s n ih => simp only [join,blank,ih,union_empty]; rfl

theorem join_assoc (x y z : s.Slice) :
    s.join (s.join x y) z = s.join x (s.join y z) := by
  induction s with
  | base n => exact union_assoc _ _ _
  | step s n ih => simp only [join,ih,union_assoc]

theorem Separate.last {x y : s.Slice} (h : s.Separate x y) :
    Disjoint (s.top x) (s.top y) := by
  cases s with
  | base => exact h
  | step => exact h.2

@[simp] theorem sep_empty (x : s.Slice) : s.Separate x s.blank := by
  induction s with
  | base => exact disjoint_empty_right _
  | step s n ih => simp [Separate,blank,ih]

@[simp] theorem empty_sep (x : s.Slice) : s.Separate s.blank x := by
  induction s with
  | base => exact disjoint_empty_left _
  | step s n ih => simp [Separate,blank,ih]

theorem sep_join (x y z : s.Slice) :
    s.Separate x (s.join y z) ↔ s.Separate x y ∧ s.Separate x z := by
  induction s with
  | base => exact disjoint_union_right
  | step s n ih =>
    simp only [Separate,join,disjoint_union_right,ih,and_assoc,and_left_comm,and_comm]

theorem join_sep (x y z : s.Slice) :
    s.Separate (s.join x y) z ↔ s.Separate x z ∧ s.Separate y z := by
  induction s with
  | base => exact disjoint_union_left
  | step s n ih =>
    simp only [Separate,join,disjoint_union_left,ih,and_assoc,and_left_comm,and_comm]

theorem Separate.count {x y : s.Slice} (h : s.Separate x y) :
    s.terminals (s.join x y) = s.terminals x + s.terminals y := by
  induction s with
  | base n => exact card_union_of_disjoint h
  | step s n ih => exact ih h.1

end FastLDMI.Blocking.Root.Shape
