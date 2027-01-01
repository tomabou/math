import FastLDMI.TS2.Activation.Level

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

def pull (L : Matrix V V K) (f : V → K) := f ᵥ* L⁻¹

def spoke (b : V) (f : V → K) : Matrix V V K :=
  vecMulVec (unitVec K b) f - vecMulVec f (unitVec K b)

@[simp] theorem atHead (b : V) (f : V → K) (j : V) (z : f b = 0) :
    spoke b f b j = f j := by simp [spoke,vecMulVec_apply,z,unitVec]
@[simp] theorem atTail (b : V) (f : V → K) (i : V) (z : f b = 0) :
    spoke b f i b = -f i := by simp [spoke,vecMulVec_apply,z,unitVec]

theorem apart (f : V → K) (e : i ≠ b₀) (k : j ≠ b₀) : spoke b₀ f i j = 0 := by
  simp [spoke,vecMulVec_apply,unitVec,Pi.single_apply,e,k]

theorem alternating (b : V) (f : V → K) : Alt (spoke b f) := by
  constructor
  · intro i; simp [spoke,vecMulVec_apply,mul_comm]
  intro i j; simp [spoke,vecMulVec_apply,mul_comm]

variable (d : Arbor.Forest P All y L) (s : P.mate b₀ = b₀)
include d s

theorem unit : unitVec K b₀ ᵥ* L = unitVec K b₀ := by
  ext i
  have e : L b₀ b₀ = 1 := by
    have e := (d.faces b₀ trivial).point
    rw [d.toSurface.single trivial s] at e
    exact e s
  by_cases n : i = b₀
  · subst i
    simp [vecMul,dotProduct,unitVec,Pi.single_apply,ite_mul,e]
  have u : L b₀ i = 0 :=
    by_contra fun h => n (d.isolated trivial s trivial (d.block b₀ i trivial trivial h).symm)
  simp [vecMul,dotProduct,unitVec,Pi.single_apply,ite_mul,n,u]

theorem pull_unit : pull L (unitVec K b₀) = unitVec K b₀ :=
  calc
    _ = unitVec K b₀ ᵥ* L ᵥ* L⁻¹ := congrArg (· ᵥ* L⁻¹) (unit d s).symm
    _ = _ := by rw [vecMul_vecMul,mul_nonsing_inv _ d.toSurface.whole.2.1,vecMul_one]

theorem spoke_inBasis (f : V → K) :
    Table.inBasis L (spoke b₀ f) = spoke b₀ (pull L f) := by
  rw [Table.inBasis,spoke,Matrix.mul_sub,Matrix.sub_mul,mul_vecMulVec,
    mul_vecMulVec,vecMulVec_mul,vecMulVec_mul,mulVec_transpose,mulVec_transpose]
  unfold spoke
  rw [show unitVec K b₀ ᵥ* L⁻¹ = _ from pull_unit d s]
  rfl

end Gauge

end
end FastLDMI.TS2
