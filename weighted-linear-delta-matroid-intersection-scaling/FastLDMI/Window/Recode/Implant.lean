import FastLDMI.Window.Recode.Base

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Recode
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

variable {V U E K : Type} [Fintype V] [Fintype U] [Fintype E]
  [DecidableEq V] [DecidableEq U] [DecidableEq E] [Field K]
  {C : V → Prop} {D : U → Prop} {e : U → V} {g : V → U} {j : E → U}
  {P : Input V K} {Q : Input U K} {L M R J : Matrix V V K} {h i : V}
  {f : V → K} {q : V → ℤ} {l : ℤ} {b : Bed V K} {x : Store V K}
  {a : V → Twig V K} {t : Twig V K} {n : ℕ}

open Tier.Sectional
variable {A B : Matrix U U K} {T : Matrix V V K} {k : V}

def implant (C : V → Prop) (g : V → U) (A : Matrix U U K) :=
  part C (A.submatrix g g)

theorem implanted (C : V → Prop) (g : V → U) (A : Matrix U U K) :
    Tier.Trial.Confined C (implant C g A) :=
  fun i j h => by by_contra p;exact h (if_neg p)

theorem from_sub (u : Arbor.Span C e) (a : Tier.Trial.Confined C T)
    (b : T.submatrix e e = 1) : T = 1 := by
  rw [←restrict_one u] at b
  ext i j
  by_contra h
  obtain ⟨r,s⟩ := a i j h
  obtain ⟨i,rfl⟩ := u.fill i r
  obtain ⟨j,rfl⟩ := u.fill j s
  exact h (congrFun (congrFun b i) j)

namespace Zone
variable (u : Zone C e g)
include u

theorem read (A : Matrix U U K) : (implant C g A).submatrix e e = A := by
  ext i j
  rw [Matrix.submatrix_apply,implant,part_here (u.mem i) (u.mem j),
    Matrix.submatrix_apply,u.right,u.right]

theorem inverse (w : IsUnit A.det) : implant C g A * implant C g A⁻¹ = 1 := by
  apply from_sub u.toSpan (confined_mul (implanted _ _ _) (implanted _ _ _))
  rw [restrict_mul u.toSpan (confined_split (implanted _ _ _)),u.read,u.read,mul_nonsing_inv _ w]

theorem unit (w : IsUnit A.det) : IsUnit (implant C g A).det :=
  IsUnit.of_mul_eq_one (b:=(implant C g A⁻¹).det)
    (by rw [←det_mul,u.inverse w,det_one])

theorem inv (w : IsUnit A.det) : (implant C g A)⁻¹ = implant C g A⁻¹ :=
  Matrix.inv_eq_right_inv (u.inverse w)

theorem transform (A : Matrix U U K) (L : Matrix V V K) :
    (implant C g A * L).submatrix e e = A * L.submatrix e e := by
  rw [restrict_mul u.toSpan (confined_split (implanted _ _ _)),u.read]

theorem agrees (A : Matrix U U K) (L : Matrix V V K) (a : C i) (b : C k) :
    ((A * L.submatrix e e).submatrix g g) i k = (implant C g A * L) i k := by
  rw [←u.transform,Matrix.submatrix_submatrix,Matrix.submatrix_apply,
    Function.comp_apply,Function.comp_apply,u.back _ a,u.back _ b]

end Zone

theorem other (t : Tier.Trial.Confined C T) (p : ¬ C i) (k : V) (L : Matrix V V K) :
    (T * L) i k = L i k := by
  have y (j : V) : T i j = (1 : Matrix V V K) i j := by by_contra h;exact p (t i j h).1
  simpa only [Matrix.mul_apply,y,Matrix.one_mul] using
    (congrFun (congrFun (Matrix.one_mul L) i) k)

end Recode

end
end FastLDMI.Gliding
