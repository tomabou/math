import NR15.Flag.PierRead
import NR15.Flag.PierReply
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
namespace Machine
open NR15.Flag.Ordered.Bottom.Pass
open Parameters

def request (p : Size) (d : Market.Desk F) (K : Grid F) (X : State F) (G : ℕ) : Pier.Request F :=
  ((Ordered.Pale.Slip.clear (mounted d K),shelf X),(labels p d,flags (counter d G (mounted d K))),
    d.n,Harbor.dark d,X.2.2.2)

variable {t : ℝ} (v : Point c p d K) (g : Fund c p t)
include v g
theorem tags_cost :
    (d.n:ℝ)*((Course.visits d.n (Harbor.dark d):ℝ)+1) ≤ t := by
  have w := logFactor_mono v.dims
  have l : Course.visits d.n (Harbor.dark d)+1 ≤
      200*((logFactor (total p)+1)*rank p) := by
    have a := Nat.mul_le_mul (Nat.add_le_add_right w 1) v.width
    have b : rank p ≤ (logFactor (total p)+1)*rank p :=
      Nat.le_mul_of_pos_left (rank p) (Nat.succ_pos _)
    unfold Course.visits Course.count quota
    have := v.width
    have := v.positive
    omega
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,← Nat.cast_mul]
  refine (Nat.cast_le.mpr ((Nat.mul_le_mul v.dims l).trans ?_)).trans g.logs
  nlinarith only [Nat.zero_le ((logFactor (total p)+1)*total p*rank p)]

theorem stock_cost :
    (Ridge.extentCount (world d):ℝ)*((d.n:ℝ)+1) ≤ t := by
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,← Nat.cast_mul]
  have h : d.n+1 ≤ 2*total p := by have := v.pos;have := v.dims;omega
  refine (Nat.cast_le.mpr ((Nat.mul_le_mul v.slots h).trans ?_)).trans g.simple
  nlinarith only [Nat.zero_le (rank p*total p)]

theorem fits {X : State F} (w : active ok pos c p d X) (G : ℕ) :
    Pier.Fits (request p d K X G) t := by
  obtain ⟨u,rfl⟩ := w
  have z := record u v
  have r := profiled d v.table
  refine ⟨?_,(g.funds v).width,(Nat.cast_le.mpr (v.width.trans v.rows)).trans g.size,?_,?_⟩
  · intro b
    refine ⟨g.enough,?_,Pier.capacity r z b,tags_cost v g⟩
    change (Vault.cap (Pier.led (mounted d K) (shelf u.out) b):ℝ)*((d.n:ℝ)+1) ≤ t
    rw [Pier.cap_card r]
    exact stock_cost v g
  · change (Harbor.dark d:ℝ)*(d.n:ℝ) ≤ t
    rw [← Nat.cast_mul,Nat.mul_comm]
    exact (Nat.cast_le.mpr (Nat.mul_le_mul
      (v.dims.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 10000))) v.width)).trans g.simple
  refine (Nat.cast_le.mpr ?_).trans g.small
  refine (Nat.log_le_self 2 (d.n+2)).trans ?_
  have := v.pos
  have := v.dims
  omega

end Machine
end NR15.Flag.Aux.Epoch
