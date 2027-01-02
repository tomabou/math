import NR15.Flag.SeasonBuffer
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
open NR15.Flag.Aux.Ridge
variable {ok : NR15.Root.TF.Sound F J} {pos : 0 < δ}
variable {u : Archive ok pos c p d}
namespace Parameters

theorem nonneg (δ : ℝ) (c : ℕ) (p : Size) : 0 ≤ scalar δ c p := by
  unfold scalar Credit.factor Credit.unit Replay.fee Replay.factor Replay.power
  positivity

variable (v : Sized c p) (m : Cover δ c k)
include v m
theorem fit {n i : ℕ} (l : total p*rank p ≤ n) (h : i ≤ buffer c p*n) :
    2*expense c p + scalar δ c p * (i:ℝ) ≤ unit δ k p * n := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (m.scaling p v) (Nat.cast_nonneg n))
  rw [add_mul, mul_assoc 2, mul_assoc (scalar δ c p)]
  rw [expense,Nat.cast_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l) (Nat.cast_nonneg (maintenance c p))) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (by rw [← Nat.cast_mul];exact Nat.cast_le.mpr h) (nonneg ..))

theorem secured :
    2*expense c p + scalar δ c p * ((service p + 2*capital c p:ℕ):ℝ) ≤ reserve δ k p := by
  rw [reserve,rate,mul_assoc,← Nat.cast_mul]
  exact fit v m (small_base v) (capacity v)

theorem funded (a : Change d e) :
    2*expense c p + scalar δ c p * ((3*service p + 2*allowance p a:ℕ):ℝ) ≤ charge δ k p a :=
  fit v m (small_amount p a) (next_budget v a)

theorem extra : expense c p ≤ rate δ k p := by
  have m₀ := m.scaling p v
  have h : (maintenance c p:ℝ) ≤ unit δ k p :=
    (show (maintenance c p:ℝ) ≤ 2*(maintenance c p:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) (maintenance c p)]).trans
    ((le_add_of_nonneg_right (mul_nonneg (nonneg ..) (Nat.cast_nonneg _))).trans m₀)
  rw [expense,Nat.cast_mul];exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

def equity (δ : ℝ) (c : ℕ) (p : Size) (z : ℕ) :=
  scalar δ c p * ((2*(capital c p-z):ℕ):ℝ)

theorem equity_bound (z : ℕ) : 0 ≤ equity δ c p z ∧ equity δ c p z ≤ reserve δ k p := by
  refine ⟨mul_nonneg (nonneg ..) (Nat.cast_nonneg _),?_⟩
  have h : 0 ≤ expense c p := zero_le_one.trans (positive v)
  refine le_trans ?_ (secured v m)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (nonneg ..)

theorem start (z : ℕ) (l : z ≤ capital c p) :
    scalar δ c p * ((service p+z:ℕ):ℝ) ≤ reserve δ k p := by
  have h : 0 ≤ expense c p := zero_le_one.trans (positive v)
  refine le_trans ?_ (secured v m)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (nonneg ..)

theorem next (a : Change d e) {u t x y : ℕ}
    (l : t ≤ capital c p) (g : u + x + y ≤ t + allowance p a) :
    let buy := expense c p + scalar δ c p * ((service p+x:ℕ):ℝ)
    buy + (buy + scalar δ c p * ((service p+y:ℕ):ℝ)) + equity δ c p t ≤
      equity δ c p u + charge δ k p a := by
  intro buy
  have d : 2*(service p+x)+(service p+y)+2*(capital c p-t) ≤
      2*(capital c p-u)+(3*service p+2*allowance p a) := by omega
  have e := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr d) (nonneg δ c p)
  refine le_trans ?_ (add_le_add (le_refl _) (funded v m a))
  unfold buy equity
  push_cast at e ⊢
  linarith only [e]

end Parameters
end NR15.Flag.Aux.Epoch
