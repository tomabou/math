import NR15.Root.FareRaise
import NR15.Root.PhaseBill

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fare
open NR53 NR15.Run Finset NR15.Band Real
open NR15.Gate.Track (Context Running Level Tariff Cache potential escrow)
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F : Type} [Field F] [DecidableEq F]
    {N Q G R H Z g W W' m n i j k p q t T : ℕ} {ε z z' η η₁ η₂ η' : ℝ}
    {c : Gate.Board} {a : Cache F} {D D' : Port.Factors F} {P : Finset ℕ}

variable {L : ℕ}
open Board.Phase (viable)

/-- The numerical widths of the WP program may exceed the original rank parameter.
The trial limit is adjusted in its last regime to keep the same branch. -/
structure Basis (N Q R g G H : ℕ) (ε : ℝ) : Prop where
  large : 2^20 ≤ R
  positive : 0 < g
  span : g ≤ G
  limit : G ≤ Q
  extra : R+1 ≤ Q
  fit : Q ≤ N
  early : G^5 < Q ↔ g^5 < R
  short : g^8 < R → G^8 ≤ Q
  height : (3*Q+4)*N < 2^H
  slack : 0 < ε

def power (Q R g W : ℕ) := if g^8 < R then Short.width Q W else (1:ℝ)/2
def exponent (Q R g G W : ℕ) := if g^8 < R then
    Short.price (Short.level Q G) (Short.width Q W)-2 else Short.level Q G/2

structure Peak (R g W : ℕ) : Prop where
  pos : 0 < W
  small : g^8 < R → W^6 ≤ R^3*g^8

variable (b : Basis N Q R g G H ε) (w : Peak R g W)
include b
theorem Basis.posQ : 1 < Q := by have := b.extra; have := b.large; omega
theorem Basis.posG : 0 < G := b.positive.trans_le b.span

theorem Basis.low (h : g^8 < R) : G^5 < Q :=
  b.early.mpr ((Nat.pow_le_pow_right b.positive (by decide : 5 ≤ 8)).trans_lt h)

theorem Basis.origin : Peak R g 1 := by
  have a : 0 < R := by have := b.large;omega
  exact ⟨by decide,fun _ => by rw [one_pow]; exact Nat.mul_pos (pow_pos a _) (pow_pos b.positive _)⟩

include w
theorem Basis.setup :
    Band.Setup N Q G H (power Q R g W) (exponent Q R g G W) ε := by
  have ca : Band.Case Q G (power Q R g W) (exponent Q R g G W) := by
    refine ⟨b.large.trans ((Nat.le_succ _).trans b.extra),b.posG,b.limit,?_,?_⟩
    · intro s
      unfold power exponent; split
      next t =>
        rw [add_sub_cancel]
        exact Short.on_light b.posQ b.posG w.pos (b.short t)
          ((w.small t).trans (Nat.mul_le_mul (Nat.pow_le_pow_left ((Nat.le_succ _).trans b.extra) _)
            (Nat.pow_le_pow_left b.span _)))
      exact Short.on_medium b.posQ b.posG s.le
    intro t
    have h : ¬g^8 < R := mt b.low t.not_gt
    simp [power,exponent,h]
  exact ⟨ca,b.fit,(Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ ca.fits) _)).trans_lt b.height,b.slack⟩

theorem Basis.allowed : Band.allowance Q G W (exponent Q R g G W) := by
  unfold exponent; split
  · exact light_allowed b.posQ b.posG w.pos
  rw [Band.allowance,regular_price b.posQ b.posG]
  exact le_add_of_nonneg_right (by positivity)

theorem Basis.cover : power Q R g W ≤ 1/2 + exponent Q R g G W := by
  unfold power exponent; split
  · unfold Short.price
    linarith [le_max_right (2+Short.level Q G/2) (3/2+Short.width Q W)]
  exact le_add_of_nonneg_right (div_nonneg (Short.level_pos b.posQ b.posG) (by norm_num))

end NR15.Root.Fare
