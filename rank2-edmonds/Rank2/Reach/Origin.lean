import Rank2.Reach.TwoSets

/-! Specializing columns and all their two-row minors at the origin. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K} {s : Support m} {i j : Fin m}
local notation "T" => Line m
open Internal

def genL (A : Matrix I T K) (B : Matrix T T K) :=
  outL (A.map (liftHom m K)) (B.map (liftHom m K)) (vars m K)
def genR (B : Matrix T T K) (D : Matrix T J K) :=
  inR (B.map (liftHom m K)) (D.map (liftHom m K)) (vars m K)

def numL (A : Matrix I T K) (B : Matrix T T K) :=
  aTop (A.map (MvPolynomial.C : K →+* Pol m K)) (B.map MvPolynomial.C) MvPolynomial.X

def numR (B : Matrix T T K) (D : Matrix T J K) :=
  dTop (B.map (MvPolynomial.C : K →+* Pol m K)) (D.map MvPolynomial.C) MvPolynomial.X

def coeff (B : Matrix T T K) := den (B.map (liftHom m K)) (vars m K)

def sp (m : ℕ) (K : Type) [Field K] : FunctionField m K → K :=
  fun x => MvPolynomial.eval (0 : Fin m → K)
    (Function.invFun (algebraMap (Pol m K) (FunctionField m K)) x)

theorem sp_on (p : Pol m K) :
    sp m K (algebraMap (Pol m K) (FunctionField m K) p) = MvPolynomial.eval 0 p := by
  unfold sp
  rw [Function.leftInverse_invFun (IsFractionRing.injective _ _)]

theorem sp_zero : sp m K 0 = 0 := by
  simpa using sp_on (0 : Pol m K)

theorem sp_left (p : I) (l : T) :
    sp m K (coeff B * genL A B p l) = A p l := by
  let g := algebraMap (Pol m K) (FunctionField m K)
  have e₁ : (numL A B).map g = coeff B • genL A B := by
    rw [numL,aTop_map]
    exact aTop_value (good B) _
  have e₂ : (numL A B).map (MvPolynomial.eval (0 : Fin m → K)) = A := by
    rw [numL,aTop_map]
    have e₀ {U V : Type} (M : Matrix U V K) :
        (M.map (MvPolynomial.C : K →+* Pol m K)).map (MvPolynomial.eval (0 : Fin m → K)) = M := by
      ext i j; simp
    rw [e₀,e₀,show ⇑(MvPolynomial.eval (0 : Fin m → K)) ∘ MvPolynomial.X = 0 by funext i; simp]
    simp [aTop,den,top,scale_field,scal_zero]
  change sp m K ((coeff B • genL A B) p l) = _
  rw [← e₁,Matrix.map_apply,sp_on]
  exact congrArg (fun M : Matrix I T K => M p l) e₂

theorem sp_right (l : T) (q : J) :
    sp m K (coeff B * genR B D l q) = D l q := by
  let g := algebraMap (Pol m K) (FunctionField m K)
  have e₁ : (numR B D).map g = coeff B • genR B D := by
    rw [numR,dTop_map]
    exact dTop_value (good B) _
  have e₂ : (numR B D).map (MvPolynomial.eval (0 : Fin m → K)) = D := by
    rw [numR,dTop_map]
    have e₀ {U V : Type} (M : Matrix U V K) :
        (M.map (MvPolynomial.C : K →+* Pol m K)).map (MvPolynomial.eval (0 : Fin m → K)) = M := by
      ext i j; simp
    rw [e₀,e₀,show ⇑(MvPolynomial.eval (0 : Fin m → K)) ∘ MvPolynomial.X = 0 by funext i; simp]
    simp [dTop,den,top,scale_field,scal_zero]
  change sp m K ((coeff B • genR B D) l q) = _
  rw [← e₁,Matrix.map_apply,sp_on]
  exact congrArg (fun M : Matrix T J K => M l q) e₂

theorem sp_pair (p q : I) (l r : T) :
    sp m K ((coeff B * genL A B p l)*(coeff B * genL A B q r)) = A p l * A q r := by
  let g := algebraMap (Pol m K) (FunctionField m K)
  have e₁ : (numL A B).map g = coeff B • genL A B := by
    rw [numL,aTop_map]
    exact aTop_value (good B) _
  rw [← sp_left (A:=A) (B:=B) p l,← sp_left (A:=A) (B:=B) q r]
  change sp m K (((coeff B • genL A B) p l)*((coeff B • genL A B) q r)) =
    sp m K ((coeff B • genL A B) p l)*sp m K ((coeff B • genL A B) q r)
  simp only [← e₁,Matrix.map_apply,g]
  rw [← map_mul,sp_on,sp_on,sp_on,map_mul]

theorem sp_parallel (l r : T) (h : Parallel ((genL A B).col l) ((genL A B).col r)) :
    Parallel (A.col l) (A.col r) := by
  intro p q
  change A p l * A q r = A q l * A p r
  rw [← sp_pair (B:=B),← sp_pair (B:=B) q p l r]
  apply congrArg
  rw [mul_mul_mul_comm,mul_mul_mul_comm (coeff B) _ (coeff B)]
  exact congrArg (coeff B * coeff B * ·) (h p q)

theorem live_witness (h : Live A) (i : Fin m) : ∃ u, A.col (i,u) ≠ 0 := by
  by_contra! h'
  apply h i
  ext p u
  exact congrFun (h' u) p

theorem genLive (h : Live A) (B : Matrix T T K) : Live (genL A B) := by
  intro i hi
  obtain ⟨u,hu⟩ := live_witness h i
  apply hu
  funext p
  have e : genL A B p (i,u) = 0 := congrArg (fun M : Matrix I (Fin 2) _ => M p u) hi
  change A p (i,u) = 0
  rw [← sp_left (A:=A) (B:=B),e,mul_zero,sp_zero]

end Rank2.Reach
