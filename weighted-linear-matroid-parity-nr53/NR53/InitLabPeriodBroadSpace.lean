import NR53.InitLabPeriodBroadCap
import NR53.RescanStash
import NR53.StreamRateBuild
import NR53.HeightFactor
import NR53.CountSource

/-! Fit an ordinary ticket count and a depth bound into the archive budget at the same ambient width. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Wedge Spin Spin.Fold Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m d o k i j p r : ℕ} {x : Refill.File F} {y : Cabinet F}
namespace Bound
namespace Broad
open Restart Ordinary Phase Substitute.Pool
variable {a : Settings} {A : Mat F a.1.1 a.1.2}
  {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d} {z : State F} {N : ℕ}

variable {δ : ℝ} {I : Type*} {T : I → ℝ} {Q : I → ℕ}
open Packing

theorem many (r : Room a z N) : 200 ≤ N := by
  have b : 2 ≤ a.2.1.1 := by
    by_contra! l
    have := Nat.pow_le_pow_left (show a.2.1.1 ≤ 1 by omega) 12
    rw [one_pow] at this
    have := r.row
    omega
  exact (by decide : 200 ≤ 2^12).trans ((Nat.pow_le_pow_left b 12).trans r.scale)

theorem archive (r : Room a z N) (p : Rescan.Light z N)
    (b : logFactor (Roll.depth (unroll z.2.1.1)) ≤ 8*logFactor N) :
    Rounds.ArchiveSpace (a.2.1.1^12) N (width z) (height z) (tickets z.2.1.1)
      (Roll.depth (unroll z.2.1.1)) :=
  ⟨r.row,r.page,r.scale,le_trans (by decide) (many r),
    p.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))),b⟩

theorem light (q : Current a A w L z) (s : Supports z N) : Rescan.Light z N := by
  have h := (tickets_le z.2.1.1).trans_eq q.full.mass
  exact (h.trans s.count).trans ((by omega : 120*N ≤ 152*N).trans
    (Nat.le_mul_of_pos_right _ (logFactor_pos N)))

theorem logDepth (r : Room a z N) (s : Supports z N) :
    logFactor (Roll.depth (unroll z.2.1.1)) ≤ 8*logFactor N := by
  have t : Restart.Short z.2.1.1 (200*(N+1)^2) := fun i h => s.height ⟨i,h⟩
  have n := many r
  have w := r.span
  have f : Roll.depth (unroll z.2.1.1) ≤ N*(N*(N+1)^2) :=
    (Rounds.depth_total t).trans (Nat.mul_le_mul
      (by change width z ≤ N;omega) (Nat.mul_le_mul_right _ n))
  have b : N*(N*(N+1)^2)+2 ≤ (N+2)^4 := by
    linarith [Nat.zero_le (N^3),Nat.zero_le (N^2),Nat.zero_le N]
  have p : N+2 < 2^(logFactor N+1) := Nat.lt_pow_succ_log_self (by decide) _
  have l := Nat.pow_lt_pow_left p (by decide : (4:ℕ) ≠ 0)
  rw [← pow_mul] at l
  have k : logFactor (Roll.depth (unroll z.2.1.1)) < (logFactor N+1)*4 :=
    Nat.log_lt_of_lt_pow (by omega) ((Nat.add_le_add_right f 2).trans_lt (b.trans_lt l))
  have := logFactor_pos N
  omega

end Broad
end Bound

end NR53.Branched.Rescan.Period
