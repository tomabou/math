import NR15.Flag.SeasonAccount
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
variable {t : ℝ}

structure Fund (c : ℕ) (p : Size) (t : ℝ) : Prop extends Sized c p where
  rent : expense c p ≤ t

namespace Fund
variable (g : Fund c p t)
include g

theorem enough : 1 ≤ t := (positive g.toSized).trans g.rent
theorem scale :
    ((10000 * spread c p ^ 2 * (c+1) * (total p * rank p) : ℕ) : ℝ) ≤ t := by
  refine (Nat.cast_le.mpr ?_).trans g.rent
  rw [Nat.mul_right_comm (10000:ℕ)]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
theorem logs :
    ((10000*(logFactor (total p)+1)*(total p*rank p) : ℕ):ℝ) ≤ t := by
  refine (Nat.cast_le.mpr ?_).trans g.rent
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))))
theorem broad :
    ((10000 * spread c p ^ 2 * (total p * rank p) : ℕ) : ℝ) ≤ t :=
  (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))).trans g.scale
theorem wide : ((10000*spread c p*total p:ℕ):ℝ) ≤ t :=
  (Nat.cast_le.mpr (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _))
    (Nat.le_mul_of_pos_right _ g.positive))).trans g.broad
theorem simple : ((10000*total p*rank p:ℕ):ℝ) ≤ t := by
  rw [Nat.mul_assoc]
  exact (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _
    (pow_pos (pos c p) 2)))).trans g.broad
theorem small : ((10000*total p:ℕ):ℝ) ≤ t :=
  (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ g.positive)).trans g.simple
theorem slots : (↑(7*rank p:ℕ):ℝ) ≤ t :=
  (Nat.cast_le.mpr (Nat.mul_le_mul (by decide : 7 ≤ 10000) g.rows)).trans g.small
theorem size : (total p:ℝ) ≤ t :=
  (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by decide : 0 < 10000))).trans g.small
theorem funds (v : Point c p d K) : Room d t := by
  have y := (Nat.cast_le.mpr g.rows).trans g.size
  exact ⟨g.enough,(Nat.cast_le.mpr v.singles).trans y,(Nat.cast_le.mpr v.dims).trans g.size,
    (Nat.cast_le.mpr v.width).trans y,
    (Nat.cast_le.mpr (Nat.mul_le_mul (by decide : 2 ≤ 10000) v.pairs)).trans g.small⟩
theorem meter : (↑(7*rank p:ℕ):ℝ)*↑(7*rank p:ℕ) ≤ t := by
  rw [← Nat.cast_mul]
  refine (Nat.cast_le.mpr ?_).trans g.simple
  exact (Nat.mul_le_mul_left (7*rank p) (Nat.mul_le_mul_left 7 g.rows)).trans
    (by nlinarith only [Nat.zero_le (total p*rank p)])
theorem levels (v : Point c p d K) : Level.rate (world d) ≤ t := by
  let x := world d
  have h : Level.width x ≤ total p := d.q.filed.length.trans_le v.dims
  have y : Level.count x ≤ rank p := v.width
  have l : Level.capacity x ≤ 7*rank p := by
    unfold Level.capacity;have := g.positive;omega
  have w : Level.width x + Level.count x + 1 ≤ 3*total p := by
    have := g.toSized.pos
    have := g.rows
    omega
  have j := Nat.mul_le_mul l (Nat.mul_le_mul v.short w)
  unfold Level.rate Level.workRate Level.scanRate
  push_cast at *
  refine le_trans ?_ g.logs
  have m := (Nat.cast_le (α:=ℝ)).mpr j
  unfold x at m
  push_cast at m ⊢
  linarith only [m,show (0:ℝ) ≤ logFactor (total p)*total p*rank p by positivity,
    show (0:ℝ) ≤ total p*rank p by positivity]

theorem plan (v : Point c p d K) :
    ((Torch.planFee (Ordered.Pale.Slip.clear (mounted d K))):ℝ) ≤ t := by
  have u : Torch.amount d.n + 1 ≤ 4*total p*(logFactor (total p)+1) := by
    have l : d.n+2 ≤ 3*total p := by have := g.toSized.pos;have := v.dims;omega
    have m : logFactor d.n ≤ logFactor (total p) := Nat.log_mono_right (Nat.add_le_add_right v.dims 2)
    unfold Torch.amount
    have e := Nat.mul_le_mul l (Nat.succ_le_succ m)
    linarith only [e,Nat.mul_pos g.toSized.pos (Nat.succ_pos (logFactor (total p)))]
  refine (Nat.cast_le.mpr ((Torch.plan_le (profiled d v.table)).trans
    ((Nat.mul_le_mul v.slots u).trans ?_))).trans g.logs
  linarith only [Nat.zero_le (rank p*total p*(logFactor (total p)+1))]
end Fund

end Parameters
end NR15.Flag.Aux.Epoch
