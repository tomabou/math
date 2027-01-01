import FastLDMI.TS2.Gauge.Spoke

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Gauge

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {D : V → Prop} {y z : Store V K} {o : V → ℤ}
    {t : Twig V K} {R J : Matrix V V K}

open Star (unitVec)
variable {b₀ : V} {f g₀ : V → K}

open Activation

variable (d : Arbor.Forest P All y L) (s : P.mate b₀ = b₀)
include d s

theorem here (i : V) : L⁻¹ i b₀ = if i = b₀ then 1 else 0 := by
  by_cases e : i = b₀
  · subst i
    have p := congrFun (pull_unit d s) b₀
    simpa [pull,vecMul,dotProduct,unitVec,Pi.single_apply,ite_mul] using p
  have q := d.toSurface.whole.1.inv
  exact (q.zero (fun b => e (d.isolated trivial s trivial b))).trans (if_neg e).symm

theorem pull_at (f : V → K) : pull L f b₀ = f b₀ := by
  simp [pull,vecMul,dotProduct,here d s,mul_ite]

theorem idle (a : ∀ j, P.mat b₀ j = 0) (j : V) : y.B b₀ j = 0 := by
  rw [d.toSurface.whole.2.2,exterior,of_apply]
  split
  · rfl
  rw [Table.inBasis,mul_apply]
  apply sum_eq_zero
  intro i _
  have r : ((L⁻¹)ᵀ * -P.mat) b₀ i = 0 := by
    simp [mul_apply,here d s,a,ite_mul]
  rw [r,zero_mul]

theorem border_change (f : V → K) :
    exterior y.m L (P.mat - spoke b₀ f) = y.B + spoke b₀ (pull L f) := by
  have p : Table.inBasis L (-(P.mat - spoke b₀ f)) =
      Table.inBasis L (-P.mat) + spoke b₀ (pull L f) := by
    rw [←spoke_inBasis d s f,neg_sub,sub_eq_neg_add]
    simp only [Table.inBasis,Matrix.mul_add,Matrix.add_mul]
  ext i j
  rw [d.toSurface.whole.2.2,exterior,exterior,add_apply,of_apply,of_apply,p,add_apply]
  split
  · rename_i e
    by_cases z : i = b₀
    · subst i
      have : j = b₀ := d.isolated trivial s trivial e.symm
      rw [this,show spoke b₀ (pull L f) b₀ b₀ = 0 from (alternating ..).diag _]
      simp
    have z' : j ≠ b₀ := fun h => z (d.isolated trivial s trivial (h ▸ e))
    rw [apart _ z z',add_zero]
  rfl

end Gauge

end
end FastLDMI.TS2
