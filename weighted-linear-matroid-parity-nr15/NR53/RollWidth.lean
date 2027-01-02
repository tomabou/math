import NR53.RollGrowth
import NR53.RankCostBudget

/-! A uniform logarithmic level leaves room for an entire movement. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}

def horizon (n : ℕ) := OrderTree.Log.level ((n+1)^2)

theorem horizon_fit (g : b ≤ n+1) (l : k ≤ 32*(n+1)) :
    runway n b k ≤ OrderTree.limit (horizon n) := by
  have q := Nat.mul_le_mul_left (4*n) l
  apply le_trans _ (OrderTree.Log.capacity_enough _)
  unfold runway
  nlinarith

theorem horizon_wide (n : ℕ) : n ≤ 2^horizon n := by
  have h : (n+1)^2+2 < 2^Bisect.depth ((n+1)^2) := Nat.lt_pow_succ_log_self (by decide) _
  exact le_trans (show n ≤ 2^Bisect.depth ((n+1)^2) by nlinarith)
    (Nat.pow_le_pow_right (by decide) (by unfold horizon OrderTree.Log.level;omega))

/-! Only a logarithmic height is needed. The cost of obtaining the depth is included. -/
theorem horizon_log (n : ℕ) : horizon n + 1 ≤ 75 * logFactor n := by
  have p := logFactor_pos n
  have l : (n+1)^2 + 2 < (2^Bisect.depth n)^2 := by
    have h : n+2 < 2^Bisect.depth n := Nat.lt_pow_succ_log_self (by decide) _
    nlinarith
  rw [← pow_mul] at l
  have g := (Nat.log_lt_of_lt_pow (by omega : (n+1)^2+2 ≠ 0) l)
  unfold horizon OrderTree.Log.level
  unfold Bisect.depth logFactor at *
  omega

theorem horizon_code (F : Type) [Field F] [DecidableEq F] :
    Paid F id horizon (fun n => (logFactor n:ℝ)) := by
  have a := Fixed.var (F:=F) (X:=ℕ)
  have l := a.inc (.num 1)
  have h : Budget (fun n => (logFactor n:ℝ)) := by
    intro n
    change (1:ℝ) ≤ logFactor n
    exact_mod_cast (show 1 ≤ logFactor n from logFactor_pos n)
  have q : Fixed F (fun n : ℕ => (n+1)^2) := by
    simp only [pow_two]
    exact l.times l
  refine (q.paid id h).seq (((OrderTree.Log.paid_level F).pull (fun n : ℕ => (n+1)^2)).grow 75 ?_)
  intro n
  have y := horizon_log n
  unfold horizon OrderTree.Log.level Bisect.depth at y
  change (logFactor ((n+1)^2):ℝ) ≤ (75:ℕ) * (logFactor n:ℝ)
  exact_mod_cast (show logFactor ((n+1)^2) ≤ 75*logFactor n by omega)

end NR53.Front.Look.ScanEnv
