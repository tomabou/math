import NR15.Flag.MachineFund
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
namespace Fund
variable (g : Fund c p t)
include g

theorem work_bound {n m : ℕ} (h : n ≤ total p) (w : m ≤ 7*rank p) :
    (Torch.bound m n (reach c p):ℝ) ≤ t := by
  let K := total p
  let R := rank p
  let S := spread c p
  let L := reach c p
  let Z := radius p
  have r : R ≤ K := g.rows
  have p₀ : 1 ≤ K := g.toSized.pos
  have r₀ : 1 ≤ R := g.positive
  have z₀ : 1 ≤ Z := g.toSized.threshold_pos
  have l : L ≤ S*Z := by have := Parameters.enough g.toSized; dsimp [L,S,Z];omega
  have ss : 1 ≤ S^2 * (c+1) := Nat.mul_pos (pow_pos (pos c p) _) (Nat.succ_pos _)
  have e : L*L ≤ S^2*(c+1)*R := by
    apply le_trans (Nat.mul_le_mul l l)
    rw [show S*Z*(S*Z)=S^2*Z^2 by ring]
    exact (Nat.mul_le_mul_left _ g.toSized.charge).trans_eq (Nat.mul_assoc ..).symm
  have l' : L ≤ S^2*(c+1)*R :=
    le_trans (show L ≤ L*L by nlinarith) e
  have m' : m+1 ≤ 8*K := by change m ≤ 7*R at w;omega
  have u : m*(m+1) ≤ 56*(K*R) :=
    (Nat.mul_le_mul w m').trans_eq (by unfold R K;ring)
  have a : (n*L)*(2*L+1) ≤ 3*(S^2*(c+1))*(K*R) := by
    rw [Nat.mul_assoc]
    have y : L*(2*L+1) ≤ 3*(S^2*(c+1)*R) := by linarith only [e,l']
    exact (Nat.mul_le_mul h y).trans_eq (by unfold K;ring)
  have k : K*R ≤ S^2*(c+1)*(K*R) := Nat.le_mul_of_pos_left _ ss
  refine (Nat.cast_le.mpr ?_).trans g.scale
  change 2*(m*(m+1) + (n*L)*(2*L+1)) ≤ 10000*S^2*(c+1)*(K*R)
  linarith only [a,u,k,Nat.zero_le (S^2*(c+1)*(K*R))]

theorem trial (x : Cycle c p d) :
    (Torch.work (double p d x.K).1:ℝ) ≤ t := by
  have m := Torch.certified x.B.r x.B.walk.walk x.B.inc
  refine (Nat.cast_le.mpr (m.work_le (ξ:=keys p d) (x.v.measures x.B.inc))).trans ?_
  rw [m.length]
  exact g.work_bound x.v.dims x.v.slots

theorem width : (↑(2*spread c p*total p:ℕ):ℝ) ≤ t :=
  (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 10000)))).trans g.wide
theorem height : (↑(spread c p*rank p:ℕ):ℝ) ≤ t :=
  (Nat.cast_le.mpr (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide : 0 < 10000)) g.rows)).trans g.wide

theorem table_cost {b w : ℕ} (l : b ≤ spread c p * rank p) (h : w ≤ 2*spread c p*total p) :
    (b:ℝ)*w ≤ t := by
  rw [← Nat.cast_mul]
  refine (Nat.cast_le.mpr ((Nat.mul_le_mul l h).trans ?_)).trans g.broad
  linarith only [Nat.zero_le (spread c p^2*(total p*rank p))]

theorem copies :
    (↑(7*rank p*((18*work p + 2)*total p+1):ℕ):ℝ) ≤ t := by
  have y : 18*work p+2 ≤ spread c p := by unfold spread;omega
  have z : 1 ≤ spread c p * total p := Nat.mul_pos (pos c p) g.toSized.pos
  have h : (18*work p+2)*total p+1 ≤ 2*(spread c p * total p) := by
    have := Nat.mul_le_mul_right (total p) y;omega
  have k := Nat.mul_le_mul_left (7*rank p) h
  have l := Nat.mul_le_mul_right (total p*rank p) (Nat.le_self_pow (by decide : 2 ≠ 0) (spread c p))
  refine (Nat.cast_le.mpr ?_).trans g.broad
  linarith only [k,l,Nat.zero_le (spread c p^2*(total p*rank p))]

end Fund
end Parameters
end NR15.Flag.Aux.Epoch
