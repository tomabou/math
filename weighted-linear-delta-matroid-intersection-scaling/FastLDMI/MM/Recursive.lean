import FastLDMI.MM.ExprSpec
import Mathlib.Tactic.Ring

/-! Recursive code for the four-quadrant generalized inverse. At each
visit the parent frame is read, one child is run, and the correction is
computed by expressions over its output. In this implementation `A * G`
is computed twice. Both products are charged. -/

namespace FastLDMI.MM.Schur
open Matrix
open Expr

theorem width_pos (h : ℕ) : 0 < width h := by
  rw [width_eq]
  exact pow_pos (by decide) h

abbrev Frame (h : ℕ) := Stack 2 2 2 h
abbrev Env (F : Type) (h : ℕ) := Frame h × Sq F (width h)
abbrev PivotEnv (F : Type) (h : ℕ) :=
  Frame (h+1) × Sq F (width (h+1)) × Sq F (width (h+1))
abbrev Solver (F : Type) [Field F] [DecidableEq F] (h : ℕ) :=
  Expr F (Env F h) (Sq F (width h))

variable {F : Type} [Field F] [DecidableEq F] {h : ℕ}

def tip : Expr F (Frame 0) (Fin 1) := ⟨Stack.tipIndex,.basic .tipIndex⟩
def parent : Expr F (Frame (h+1)) (Frame h) := ⟨Stack.parent,.basic .parent⟩

def leaf : Solver F 0 :=
  let pos : Expr F (Env F 0) (Fin 1) := fst.pipe tip
  matrix (snd.up.up.cell pos.up.up pos.up.up).invert

def stage (child : Solver F h) (p q : Bool) :
    Expr F (PivotEnv F h) (Sq F (width (h+1))) :=
  let A : Expr F (PivotEnv F h) (Sq F (width (h+1))) := snd.left
  let G : Expr F (PivotEnv F h) (Sq F (width (h+1))) := snd.right
  let side := width_pos (h+1)
  let R := (A.pair ((A.times G side).times A side)).pipe minus
  let B := R.pipe (selectBlock (n := width h) p q)
  let H := (((fst.pipe parent).pair B).pipe child).pipe (placeBlock q p)
  let U := (eye.pair (G.times A side)).pipe minus
  let V := (eye.pair (A.times G side)).pipe minus
  (G.pair ((U.times H side).times V side)).pipe plus

def descend (child : Solver F h) (p q : Bool) (prev : Solver F (h+1)) :
    Solver F (h+1) :=
  (fst.pair (snd.pair prev)).pipe (stage child p q)

/-- These are the two clauses of one recursion on the size stack. The
natural argument indexes the tree obtained by unfolding this recursion. -/
def recursive : (h : ℕ) → Solver F h
  | 0 => leaf
  | h+1 =>
    let child := recursive h
    let u := descend child false false zeros
    let v := descend child false true u
    let w := descend child true false v
    descend child true true w

theorem leaf_val (d : Frame 0) (x : Sq F 1) :
    (leaf (F := F)).val (d,x) = scalar x := by
  cases d
  rfl

theorem stage_val (child : Solver F h) (p q : Bool) (d : Frame (h+1))
    (A G : Sq F (width (h+1))) :
    (stage child p q).val (d,A,G) =
      visit (fun B => child.val (d.parent,B)) p q A G := by
  simp only [stage, pipe, pair, times, multiply, plus_val, minus_val, eye_val,
    select_val, place_val, parent, fst, snd, left, right]
  rfl

theorem descend_val (child : Solver F h) (p q : Bool) (prev : Solver F (h+1))
    (d : Frame (h+1)) (A : Sq F (width (h+1))) :
    (descend child p q prev).val (d,A) =
      visit (fun B => child.val (d.parent,B)) p q A (prev.val (d,A)) :=
  stage_val _ _ _ _ _ _

theorem recursive_val (h : ℕ) (d : Frame h) (A : Sq F (width h)) :
    (recursive h).val (d,A) = inverse h A := by
  induction h with
  | zero => exact leaf_val d A
  | succ h ih =>
    rw [recursive]
    simp only [descend_val, zeros_val, ih]
    rfl

end FastLDMI.MM.Schur
