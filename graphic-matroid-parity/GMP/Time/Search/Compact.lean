import GMP.Time.Search.Plant

/-!
# Uniform accounting on a reduced graph

The ordered input has at most the fourth power of the vertex count
many pairs. Hence the binary logarithm used to pay small-to-large
unions can be charged using the vertex width alone.
-/

namespace GMP.Search.Schedule

open GMP.Cost GMP.Graphic UMP.HI Ordered Ordered.Input Change GMP.Outer GMP.Time

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}

structure Compact (n m : ℕ) : Prop where
  npos : 0 < n
  mpos : 0 < m
  reduced : n ≤ 4*m
  finite : m ≤ n^4

namespace Compact

variable (a : Compact n m)
include a

theorem capacity : Tree.capacity n m ≤ 21*m := by
  have := a.reduced
  have := a.mpos
  unfold Tree.capacity
  omega

theorem product : m ≤ m * width n :=
  Nat.le_mul_of_pos_right _ (width_pos a.npos)

theorem capacity_log : Nat.log 2 (Tree.capacity n m) ≤ width n * 5 := by
  refine (Nat.log_le_clog _ _).trans (Nat.clog_le_of_le_pow ?_)
  rw [pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by decide) (2*n)) 5)
  rw [mul_pow]
  exact a.capacity.trans (Nat.mul_le_mul (by decide)
    (a.finite.trans (Nat.pow_le_pow_right a.npos (by decide))))

theorem reserve :
    let N := Tree.capacity n m
    156 + 994*N + 159*n + 268*m + 10*(N*Nat.log 2 N) ≤ 23000*m*width n := by
  have h := Nat.mul_le_mul a.capacity a.capacity_log
  rw [show 21*m*(width n*5) = 105*(m*width n) by ring] at h
  have := a.product
  have := a.reduced
  have := a.mpos
  have := a.capacity
  dsimp only
  rw [Nat.mul_assoc 23000]
  omega

theorem boot_cost (hs : UMP.Independent G.matrix s) :
    let z := boot (board G s)
    z.2 + z.1.2.2.credit G s ≤ 23000*m*width n :=
  (boot_spec hs).2.2.2.trans a.reserve

end Compact
end GMP.Search.Schedule
