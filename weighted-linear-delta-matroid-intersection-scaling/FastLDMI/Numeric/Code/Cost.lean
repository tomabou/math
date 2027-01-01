import FastLDMI.Numeric.Code.Select
import FastLDMI.Numeric.Code.Edits
import FastLDMI.Numeric.Code.Motion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Cost of the numerical algorithms

Expanding the code constructors gives the quadratic polynomial below.
The input size is allowed to dominate the terminal capacity and half
the tree capacity. In particular, even a scan over every inactive slot
of the original tree is included.
-/

namespace FastLDMI.Numeric.Machine.Prog

def budget (t m : ℕ) :=
  (selection t m).bound + (normalization t m).bound + (ceilings t m).bound +
    (move t m).bound + (unitStep m).bound + (count t).bound

set_option maxHeartbeats 4000000 in
theorem budget_eq (t m : ℕ) :
    budget t m = 453 + m*1926 + m*t*1005 + m^2*2740 + t*67 := by
  dsimp only [budget, selection, selected, choose, majority, sideScore, candidates,
    small, equal, rich, rule, excess, score, normalization, normalize, pruneAll, prune,
    suppress, concentrate, opposite, collapseAll, collapse, contract, redirect, ceilings,
    limits, limit, push, move, shorten, prices, unitStep, units, count, number, degree,
    incident, touches, seek, erase, filter, card, pop, sumOn, sum, cast, atom, copy,
    left, right, pair, seq, bind, lift, fst, snd, branch, option, table, mask, forward,
    backward, tree, low, flag, tag, read, member, eq, plus, minus, times, le, lt,
    both, either, neg, xor, some, none, verts, edges, src, dst, shade, side, pos, len]
  ring

theorem budget_bound {t m n : ℕ} (hn : 0 < n) (ht : t ≤ n) (hm : m ≤ 2*n) :
    budget t m ≤ 18000*n^2 := by
  rw [budget_eq]
  calc
    _ ≤ 453 + (2*n)*1926 + (2*n)*n*1005 + (2*n)^2*2740 + n*67 := by gcongr; omega
    _ = 453 + 3919*n + 12970*n^2 := by ring
    _ ≤ 18000*n^2 := by
      have h : n ≤ n^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul_left n hn
      omega

end FastLDMI.Numeric.Machine.Prog
