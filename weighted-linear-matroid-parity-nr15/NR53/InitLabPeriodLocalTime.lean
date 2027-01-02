import NR53.InitLabPeriodLocal
import NR53.QuailLeaf
import NR53.WideLabVisitBook

/-! The one local subtree estimate is the only input needed beyond the existing recorded-book solver. The width may dominate the local row count. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Wedge Wedge.Recover Recovery
open Substitute Substitute.Pool Recovery.Labels
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D H r m N t k : ℕ} {i j : Fin n} {δ : ℝ}
  {a : Recovery.Book.Argument F} {p₀ : Recovery.Book.Solver F}
  {R : Region} {W : Set ℕ} {v : Mem F}
  {L : Set (Fin n)} {π s : Fin n → ℤ}
  {A : Tagged F (Fin n) (Fin m)} {y : Labels.Name (Recovery.Book F)}
  {z : Upper.EndPoint F} {c w : ℤ}

def SubtreeEstimate (δ : ℝ) :=
  ∀ R : Region, (Recovery.below R.S R.x).card ≤ 12*localMass R →
    R.time δ ≤ constantFor δ * Recovery.target δ (localMass R) R.N

def smallFee (δ : ℝ) (H N : ℕ) :=
  2*constantFor δ*Upper.limitRate δ H N

theorem constant_nn (e : 0 < δ) : 0 ≤ constantFor δ := by
  have u := zero_le_one.trans (Recovery.one_factor e)
  unfold constantFor
  positivity

theorem smallFee_nn (e : 0 < δ) (H N : ℕ) : 0 ≤ smallFee δ H N :=
  mul_nonneg (mul_nonneg zero_le_two (constant_nn e)) (Upper.limitRate_nn ..)

theorem LocalPages.time (e : 0 < δ) (b : SubtreeEstimate δ)
    (q : LocalPages y W R r k A j L π s)
    (d : 0 < r) (h : r+1 ≤ H) (w : r+1 ≤ N) (a : k ≤ N) :
    R.time δ ≤ (r:ℝ)*N*smallFee δ H N := by
  apply (b R q.few).trans
  rw [q.mass]
  have p := Upper.leaf_rate e h w (q.scale.trans a)
  apply (mul_le_mul_of_nonneg_left p (constant_nn e)).trans
  have t : ((r+1:ℕ):ℝ) ≤ 2*r := by exact_mod_cast (show r+1 ≤ 2*r by omega)
  have c := constant_nn e
  have u := Upper.limitRate_nn δ H N
  apply le_trans (b:=constantFor δ * (2*(r:ℝ)*N*Upper.limitRate δ H N))
  · gcongr
  unfold smallFee
  exact le_of_eq (by ring)

end NR53.Branched.Rescan.Period
