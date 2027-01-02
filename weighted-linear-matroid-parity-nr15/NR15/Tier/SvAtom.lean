import NR15.Tier.SvVector

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Wedge NR53.Wedge.Spin Matrix Skew Finset Module Classical
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "P" => (I → F) × Dual F (I → F)
local notation "Endo" => Module.End F ((I → F) × Dual F (I → F))
variable {x y : Ext F (I → F)} {u v : (I → F)} {p q r : (I → F) × Dual F (I → F)} {a b c : I} {h : (I → F) →ₗ[F] F}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {M N : Module.End F ((I → F) × Dual F (I → F))} {s t w : I → ℤ} {l d : ℤ} {A : Form F (I → F)}
  {L J : Set I}


abbrev Dir (I : Type) := I × Bool

def letter (F : Type) [Field F] (i : Dir I) : (I → F) × Dual F (I → F) :=
  if i.2 then (axis F i.1,0) else (0,coord F i.1)

def coef (p : P) (i : Dir I) : F :=
  if i.2 then p.1 i.1 else p.2 (axis F i.1)

variable {i j k : Dir I}

@[simp] theorem coef_up (p : P) (a : I) : coef p (a,true) = p.1 a := rfl
@[simp] theorem coef_dn (p : P) (a : I) : coef p (a,false) = p.2 (axis F a) := rfl

theorem coef_ext (e : ∀ i, coef p i = coef q i) : p = q := by
  refine Prod.ext (funext (fun i => e (i,true))) ?_
  apply (Pi.basisFun F I).ext
  intro a
  rw [Pi.basisFun_apply]
  exact e (a,false)

@[simp] theorem coef_zero (i : Dir I) : coef (0:P) i = 0 := by
  rcases i with ⟨i,_|_⟩ <;> rfl

theorem coef_add (p q : P) (i : Dir I) : coef (p+q) i = coef p i + coef q i := by
  rcases i with ⟨i,_|_⟩ <;> rfl

theorem coef_smul (p : P) (i : Dir I) (a : F) : coef (a • p) i = a*coef p i := by
  rcases i with ⟨i,_|_⟩ <;> rfl

def takeAt (i : Dir I) : P →ₗ[F] F :=
  ⟨⟨fun x => coef x i,fun x y => coef_add x y i⟩,fun a x => coef_smul x i a⟩

theorem coef_letter (i j : Dir I) : coef (letter F i) j = if i = j then 1 else 0 := by
  rcases i with ⟨i,_|_⟩ <;> rcases j with ⟨j,_|_⟩ <;>
    simp [coef,letter,axis,coord,Pi.single_apply,eq_comm]

theorem pair_coef (p : P) (i : Dir I) :
    cPair p (letter F i) = coef p (i.1,!i.2) := by
  rcases i with ⟨i,_|_⟩ <;> simp [coef,letter,cPair,coord]

theorem expand (p : P) : p = ∑ i, coef p i • letter F i := by
  apply coef_ext
  intro j
  change _ = takeAt j _
  rw [map_sum]
  simp [takeAt,coef_letter]

theorem expand_apply (M : Endo) (p : P) (i : Dir I) :
    coef (M p) i = ∑ j, coef p j * coef (M (letter F j)) i := by
  change takeAt i _ = _
  conv => lhs;rw [expand p,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul];rfl

end NR15.Radius
