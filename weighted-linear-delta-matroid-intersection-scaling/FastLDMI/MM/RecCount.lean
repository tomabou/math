import FastLDMI.MM.Recursive
import Mathlib.Tactic.Linarith

/-! Exact cost recurrence and a quadratic bound for all non-product work. -/

namespace FastLDMI.MM.Schur
open Expr

variable {F A B : Type} [Field F] [DecidableEq F] {h : ℕ}

theorem Expr.fst_work (s : Seed) :
    (fst (F := F) (A := A) (B := B)).work s = 1 := rfl
theorem Expr.snd_work (s : Seed) :
    (snd (F := F) (A := A) (B := B)).work s = 1 := rfl
theorem parent_work (s : Seed) :
    (parent (F := F) (h := h)).work s = 3 := rfl
theorem leaf_work (s : Seed) : (leaf (F := F)).work s = 49 := by
  simp only [leaf, work, matrix, invert, cell, Expr.read, pair, pipe, up, snd, fst, tip, Op.work, Code.work, loopCost, width]

def visitCost (n N M t : ℕ) :=
  t + 6*M + 111 + 49*N + 7*n + 280*N^2 + 26*n^2

def squareTime (s : Seed) (F : Type) [Field F] (N : ℕ) := s.work F N N N N

theorem stage_work (s : Seed) (child : Solver F h) (p q : Bool) :
    (stage child p q).work s =
      visitCost (width h) (width (h+1)) (squareTime s F (width (h+1))) (child.work s) := by
  simp only [stage, left, right, pipe_work, pair_work, times_work, plus_work, minus_work,
    fst_work, snd_work, eye_work, parent_work]
  rw [place_work (F := F) (n := width h) s q p, select_work (F := F) (n := width h) s p q]
  rw [show width h + width h = width (h+1) from rfl]
  unfold plan loopCost visitCost squareTime
  ring

theorem descend_work (s : Seed) (child : Solver F h) (p q : Bool) (prev : Solver F (h+1)) :
    (descend child p q prev).work s =
      7 + prev.work s +
      visitCost (width h) (width (h+1)) (squareTime s F (width (h+1))) (child.work s) := by
  simp only [descend, pipe_work, pair_work, fst_work, snd_work, stage_work]
  omega

def recCost (s : Seed) (F : Type) [Field F] : ℕ → ℕ
  | 0 => 49
  | h+1 =>
    let n := width h
    let N := width (h+1)
    4*recCost s F h + 24*squareTime s F N + 476 + 203*N + 28*n + 1124*N^2 + 104*n^2

theorem recursive_work (s : Seed) (h : ℕ) :
    (recursive (F := F) h).work s = recCost s F h := by
  induction h with
  | zero => exact leaf_work _
  | succ h ih =>
    rw [recursive, recCost]
    simp only [descend_work, zeros_work, ih, plan, loopCost, visitCost]
    ring

/-- The extra term `27*h` also pays for constructing the size stack. -/
theorem recCost_succ (s : Seed) (F : Type) [Field F] (h : ℕ) :
    recCost s F (h+1) + 27*(h+1) ≤
      4*(recCost s F h + 27*h) + 24*squareTime s F (width (h+1)) +
      2000*width (h+1)^2 := by
  rw [recCost]
  have h1 : 1 ≤ width (h+1) := width_pos _
  have h2 : width h ≤ width (h+1) := by rw [width]; omega
  have h3 : width (h+1) ≤ width (h+1)^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ h1
  have h4 : width h ^ 2 ≤ width (h+1)^2 := Nat.pow_le_pow_left h2 2
  omega

end FastLDMI.MM.Schur
