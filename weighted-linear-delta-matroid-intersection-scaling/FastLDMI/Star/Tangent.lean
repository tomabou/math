import FastLDMI.Star.Differential

/-!
# First and mixed responses

If a constant test annihilates the generic output it annihilates each
first and mixed direction. In characteristic two we never infer a
coefficient by dividing by a factorial.
-/

open Matrix LDMI Finset
open scoped Matrix
namespace FastLDMI.Star
variable {V F : Type} [Fintype V] [DecidableEq V] [Field F] {S : System V F}

structure Parameters (S : System V F) where
  diff : V → Differential F
  dz : ∀ i j, (diff i).d (S.z j) = if j = i then 1 else 0
  dc : ∀ i, (diff i).vec S.c = 0
  dB : ∀ i, (diff i).mat S.B = 0

namespace System
def mix (S : System V F) (i j : V) :=
    J F S.hub i *ᵥ S.P *ᵥ S.r j + J F S.hub j *ᵥ S.P *ᵥ S.r i
def bond (S : System V F) (i j : V) := S.r i ⬝ᵥ S.P *ᵥ S.r j
theorem bond_skew (S : System V F) (i j : V) : S.bond i j = -S.bond j i :=
  alternate S.altP _ _
end System

namespace Parameters
variable (d : Parameters S)
include d

theorem dL (i : V) : (d.diff i).mat S.L = J F S.hub i :=
  (d.diff i).pencil_deriv _ _ _ (d.dz i)

theorem dM (i : V) : (d.diff i).mat S.M = S.M * J F S.hub i * S.P := by
  have b := congrArg (d.diff i).mat S.M_expand
  rw [Differential.mat_add,Differential.mat_one,zero_add,Differential.mm,
    d.dL,show (d.diff i).mat S.P = S.B * (d.diff i).mat S.M from by
      rw [System.P,Differential.mm,d.dB,zero_mul,zero_add]] at b
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [Matrix.mul_assoc,← mulVec_mulVec]
  apply S.unique
  have g := congrArg (fun A : Square V F => A *ᵥ v) b
  simpa only [add_mulVec,← mulVec_mulVec] using g

theorem dP (i : V) : (d.diff i).mat S.P = S.P * J F S.hub i * S.P := by
  have e : (d.diff i).mat S.P = S.B * (d.diff i).mat S.M := by
    rw [System.P,Differential.mm,d.dB,zero_mul,zero_add]
  rw [e,d.dM,← Matrix.mul_assoc,← Matrix.mul_assoc]; rfl

theorem dw (i : V) : (d.diff i).vec S.w = S.M *ᵥ S.r i := by
  have e := congrArg (d.diff i).vec S.w_vec
  have f := congrArg (d.diff i).vec S.y_vec
  rw [Differential.vec_add,d.dc,zero_add,Differential.mv,d.dB,zero_mulVec,zero_add] at f
  rw [Differential.mv,d.dL,f] at e
  exact S.unique e

theorem dy (i : V) : (d.diff i).vec S.y = S.P *ᵥ S.r i := by
  have e := congrArg (d.diff i).vec S.y_vec
  rw [Differential.vec_add,d.dc,zero_add,Differential.mv,d.dB,zero_mulVec,zero_add,d.dw,
    ← S.P_vec] at e
  exact e

theorem dr (i j : V) :
    (d.diff i).vec (S.r j) = J F S.hub j *ᵥ S.P *ᵥ S.r i := by
  rw [System.r,Differential.mv,Differential.dJ,zero_mulVec,zero_add,d.dy]

theorem mix (i j : V) : (d.diff i).vec (S.M *ᵥ S.r j) = S.M *ᵥ S.mix i j := by
  rw [Differential.mv,d.dM,d.dr,System.mix,mulVec_add,← mulVec_mulVec,← mulVec_mulVec]

theorem response (i j : V) :
    (d.diff i).vec (S.P *ᵥ S.r j) = S.P *ᵥ S.mix i j := by
  rw [Differential.mv,d.dP,d.dr,System.mix,mulVec_add,← mulVec_mulVec,← mulVec_mulVec]


theorem first {u : V → F} (constant : ∀ i, (d.diff i).vec u = 0)
    (kill : u ⬝ᵥ S.w = 0) (i : V) : u ⬝ᵥ S.M *ᵥ S.r i = 0 := by
  have h := congrArg (d.diff i).d kill
  rwa [Differential.dot,constant,zero_dotProduct,zero_add,d.dw,map_zero] at h

theorem second {u : V → F} (constant : ∀ i, (d.diff i).vec u = 0)
    (kill : u ⬝ᵥ S.w = 0) (i j : V) : u ⬝ᵥ S.M *ᵥ S.mix i j = 0 := by
  have h := congrArg (d.diff i).d (d.first constant kill j)
  rwa [Differential.dot,constant,zero_dotProduct,zero_add,d.mix,map_zero] at h

end Parameters
end FastLDMI.Star
