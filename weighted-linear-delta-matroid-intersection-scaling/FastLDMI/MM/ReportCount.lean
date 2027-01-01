import FastLDMI.MM.Report
import FastLDMI.MM.RecCount

namespace FastLDMI.MM.Schur

open Expr
variable {F : Type} [Field F] [DecidableEq F] {m n h : ℕ}

def solveTime (s : Seed) (F : Type) [Field F] (m n h : ℕ) :=
  7 + Counts.crop n (width h) (width h) + recCost s F h + Counts.crop (width h) n m

def reportTime (s : Seed) (F : Type) [Field F] (m n h : ℕ) :=
  39 + solveTime s F m n h +
    s.work F (width h) m m n + s.work F (width h) n n m +
      loopCost m 15 + loopCost n 15 + loopCost m 9

theorem solution_work (s : Seed) (m n h : ℕ) :
    (solution (F := F) m n h).work s = solveTime s F m n h := by
  simp only [solution, solveTime, pair_work, pipe_work, resize_work, recursive_work,
    fst_work, snd_work]
  omega

theorem annotate_work (s : Seed) :
    (annotate (F := F) (m := m) (n := n)).work s = 11 + loopCost m 9 := by
  simp only [annotate, left, pipe_work, pair_work, count_work, fst_work, snd_work]
  omega

theorem describe_work (s : Seed) (hm : m ≤ width h) (hn : n ≤ width h) :
    (describe (F := F) hm hn).work s =
      35 + s.work F (width h) m m n + s.work F (width h) n n m +
        loopCost m 15 + loopCost n 15 + loopCost m 9 := by
  simp only [describe, pipe_work, pair_work, multiply_work, diagonal_work, annotate_work,
    fst_work, snd_work]
  omega

theorem report_work (s : Seed) (hm : m ≤ width h) (hn : n ≤ width h) :
    (report (F := F) h hm hn).work s = reportTime s F m n h := by
  simp only [report, reportTime, pipe_work, pair_work, describe_work, solution_work, snd_work]
  omega

theorem generalized_cost {s : Seed} (hs : Good s) (A : Rect F m n) :
    (generalized s A).cost = 13 + 27 * depth m n + solveTime s F m n (depth m n) := by
  simp only [generalized, launch_eq hs, solution_work]

theorem eliminate_cost {s : Seed} (hs : Good s) (A : Rect F m n) :
    (eliminate s A).cost = 13 + 27 * depth m n + reportTime s F m n (depth m n) := by
  simp only [eliminate, launch_eq hs, report_work]

end FastLDMI.MM.Schur
