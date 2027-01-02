import NR15.Flag.CreditMeter
import NR15.Flag.EpochProgram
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
namespace Parameters
def work (p : Size) := NR15.Root.TF.scale (total p)+6
def height (c : ℕ) (p : Size) := factor c (total p) + 10
def spread (c : ℕ) (p : Size) :=
  Ridge.Flock.fuel (total p) (work p) + 36*work p + 12 + (c+1) + 18*height c p
def levels (p : Size) := logFactor (total p)
def large (c : ℕ) (p : Size) := logFactor (spread c p*total p)+2+levels p
def reach (c : ℕ) (p : Size) := Ridge.span (cap c p) (radius p)
def service (p : Size) := Credit.service (total p) (rank p)
def scalar (δ : ℝ) (c : ℕ) (p : Size) :=
  Credit.factor δ (spread c p) (radius p) (large c p) (c+1)
def capital (c : ℕ) (p : Size) :=
  2*reach c p*((2*logFactor (total p)+1)*(3*total p*rank p))

variable (g : Sized c p)
theorem pos (c : ℕ) (p : Size) : 0 < spread c p := by unfold spread;omega
theorem length (c : ℕ) (p : Size) : 18*reach c p ≤ spread c p*radius p ∨ radius p = 0 := by
  by_cases w : radius p = 0
  · exact .inr w
  left
  refine le_trans ?_ (Nat.mul_le_mul_right _ (show 18*height c p ≤ spread c p by unfold spread;omega))
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  unfold reach Ridge.span cap height
  rw [Nat.add_mul,Nat.mul_comm (factor _ _)]
  omega
include g
theorem enough : 18*reach c p ≤ spread c p*radius p :=
  (length ..).resolve_right g.threshold_pos.ne'

theorem scale :
    Station.Menu.Cloth.Scale (total p) (rank p) (radius p) (spread c p) (large c p) := by
  refine ⟨pos ..,g.rows,g.threshold.trans (Nat.mul_le_mul_right _ ?_),?_⟩
  · unfold spread;omega
  unfold large;omega
end Parameters

namespace Point
open Parameters
variable (v : Point c p d K)
include v
theorem slots : Ridge.extentCount (world d) ≤ 7*rank p := by
  refine (Fold.cap (profiled d v.table).sound).trans ?_
  unfold Level.capacity
  have : Level.count (world d) ≤ rank p := v.width
  have := v.positive
  omega

theorem measures (inc : Growing d.n (world d) 0) : ∀ i, #(Ridge.height (profiled d v.table).sound i) ≤ reach c p :=
  Ridge.few inc
    v.depth v.toSized.pos _

theorem timeline (inc : Growing d.n (world d) 0)
    (q : Fold.Slot (world d)) :
    6*(Ridge.finish (profiled d v.table).sound q+1) ≤ spread c p*radius p := by
  let b := (profiled d v.table).sound
  have h : Ridge.pos b q + 1 ≤ reach c p := by
    rw [← Ridge.count];exact Ridge.short inc v.depth v.toSized.pos b q
  refine le_trans ?_ (enough v.toSized)
  have r : Ridge.finish b q ≤ 2*(Ridge.pos b q+1) := (Ridge.regular b q).total
  change 6*(Ridge.finish b q+1) ≤ _
  omega

theorem small (s : Fin d.n → ℤ) (paint : Paint (world d) s) :
    Ridge.Flock.Fits (profiled d v.table).sound s (total p) (rank p)
      (Parameters.work p) (Parameters.spread c p) :=
  ⟨paint,v.dims,v.width,v.rows,v.slots,by unfold Parameters.spread;omega⟩

theorem prices (pos : 0 < δ) (inc : Growing d.n (world d) 0) :
    Chamber.Means δ (profiled d v.table).sound (total p) (rank p) (radius p)
      (spread c p) (large c p) (Parameters.work p) (levels p) := by
  refine ⟨⟨Parameters.scale v.toSized,v.dims,v.toSized.threshold_pos,
    by unfold Parameters.spread;omega,by unfold large;omega,?_⟩,pos,v.width,le_rfl,?_⟩
  · intro q b
    exact (Torch.short_list (v.measures inc)).trans ((Nat.mul_le_mul_right _ (by decide : 2 ≤ 18)).trans
      (enough v.toSized))
  exact Nat.log_mono_right (v.dims.trans (Nat.le_add_right _ _))

end Point
end NR15.Flag.Aux.Epoch
