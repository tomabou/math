import Rank2.OnlineLocal.Contract
import Rank2.OnlineLocal.ServiceBound

/-! From each station procedure obtain a square procedure for
all valid restrictions. The multiplication and grouping algorithms
are independent of the restricted instance. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Local Polynomial UniformForest

theorem double_limit (n : ℕ) : limit (2*n) ≤ limit n+1 := by
  by_cases hn : n=0
  · simp [hn]
  rw [limit,limit,Nat.mul_comm 2 n,Nat.log_mul_base Nat.one_lt_two hn]

theorem large_limit (n : ℕ) : 2 ≤ limit n := Nat.le_add_left ..

theorem initial_price {x n : ℕ} (h : x ≤ n) : price x ≤ 128*limit (n+1) :=
  Nat.mul_le_mul_left _ (limit_mono (Nat.succ_le_succ h))

theorem initial_toll {x n : ℕ} (h : x ≤ n) : toll x ≤ 256*limit (n+1) := by
  have hv : limit (2*x+1) ≤ limit (n+1)+1 :=
    (limit_mono (show 2*x+1 ≤ 2*(n+1) by omega)).trans (double_limit _)
  change 128 * limit (2*x+1) ≤ _
  have := large_limit (n+1)
  omega

namespace RunnerPlan
variable {d m p k b C l : ℕ} {ε D : ℝ} {P : ℕ[X]}

abbrev Family := ∀ d m p, Square.Routine d m p
def Valid (f : Family) (ε : ℝ) (l : ℕ) (D : ℝ) (P : ℕ[X]) :=
  ∀ d m p : ℕ, l * Rank2.width m ^ 2 ≤ d → 0 < m → p = 1 ∨ p = 2 →
    Square.Certified (f d m p) D ε P

abbrev Works (f : Family) (l C : ℕ) :=
  ∀ d m p : ℕ, l * Rank2.width m ^ 2 ≤ d → 0 < m → p = 1 ∨ p = 2 →
    ∀ u : Archive m p, FF' (Square.run (f d m p) u.model) squareResult
      (C * limit (d+m+p+1)) (C * limit (d+m+p+1))

noncomputable def family (B : UniformMM.Config) (k : ℕ) (f : StationRun.Family) :
    Family := fun d m p => StationRun.family B k (f d m p)

@[macro_inline] def start {f : StationRun.Family}
    (B : UniformMM.Config) (hk : 2 ≤ k) (e : StationRun.Equipped f l C) :
    Works (family B k f) (2*k+l) (C+4096) :=
  fun d m p hd hm hp u =>
    let r := e d m p ((Nat.mul_le_mul_right _ (Nat.le_add_left ..)).trans hd) hm hp
    (StationRun.engine B hk r u).mono
      (by have := large_limit (d+m+p+1)
          have := initial_toll (show m ≤ d+m+p by omega)
          unfold StationRun.fee Anchor.fee; rw [Nat.add_mul];omega)
      (by have := large_limit (d+m+p+1)
          have := initial_price (show m ≤ d+m+p by omega)
          unfold StationRun.extra; rw [Nat.add_mul];omega)

theorem build (hε : 0 < ε) (s : StationRun.Fast ε) :
    ∃ f l D P C, 0 < D ∧ Valid f ε l D P ∧ Nonempty (Works f l C) := by
  obtain ⟨f,l,D,P,C,hD,hf,⟨e⟩⟩ := s
  obtain ⟨k,hk⟩ := OnlineFast.radix_for hε
  obtain ⟨B,U,Q,hU,hB⟩ := StationRun.supports hk hD P
  refine ⟨_,_,U,Q,_,hU,?_,⟨start B hk.min e⟩⟩
  intro d m p hd hm hp
  have ht : 2*k ≤ d := (Nat.le_add_right (2*k) l).trans
    ((Nat.le_mul_of_pos_right _ (by unfold Rank2.width;positivity)).trans hd)
  refine hB d m p ht (by unfold Rank2.width;omega) _ (hf d m p ?_ hm hp)
  exact (Nat.mul_le_mul_right _ (Nat.le_add_left ..)).trans hd

end RunnerPlan
end Rank2.OnlineLocal
