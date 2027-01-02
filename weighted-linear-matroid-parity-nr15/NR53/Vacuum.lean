import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import NR53.Hubs

/-! Contraction and the scalar coefficient in the exterior
algebra. All constructions in this file are proof objects. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module
variable {F V W Z : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup Z] [Module F Z]

abbrev Ext (F V : Type) [Field F] [AddCommGroup V] [Module F V] :=
  ExteriorAlgebra F V
abbrev gen (F : Type) [Field F] [Module F V] : V →ₗ[F] Ext F V :=
  ExteriorAlgebra.ι F
abbrev vac : Ext F V →ₐ[F] F := ExteriorAlgebra.algebraMapInv
abbrev cut : Dual F V →ₗ[F] Ext F V →ₗ[F] Ext F V :=
  CliffordAlgebra.contractLeft
abbrev push (f : V →ₗ[F] W) : Ext F V →ₐ[F] Ext F W := ExteriorAlgebra.map f

@[simp] theorem vac_gen (x : V) : vac (gen F x) = 0 :=
  ExteriorAlgebra.lift_ι_apply F (0 : V →ₗ[F] F) _ x

@[simp] theorem push_gen (f : V →ₗ[F] W) (x : V) :
    push f (gen F x) = gen F (f x) := ExteriorAlgebra.map_apply_ι _ _

@[simp] theorem cut_one (d : Dual F V) : cut d 1 = 0 :=
  CliffordAlgebra.contractLeft_one _ d

theorem cut_gen (d : Dual F V) (x : V) (a : Ext F V) :
    cut d (gen F x * a) = d x • a - gen F x * cut d a :=
  CliffordAlgebra.contractLeft_ι_mul _ _ _

theorem cut_swap (d e : Dual F V) (a : Ext F V) :
    cut d (cut e a) = - cut e (cut d a) :=
  CliffordAlgebra.contractLeft_comm _ _ _

theorem gen_swap (x y : V) :
    gen F x * gen F y = -(gen F y * gen F x) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

@[simp] theorem gen_self (x : V) : gen F x * gen F x = 0 :=
  ExteriorAlgebra.ι_sq_zero _

@[elab_as_elim] theorem induction {P : Ext F V → Prop}
    (scalar : ∀ r : F, P (algebraMap F (Ext F V) r))
    (add : ∀ x y, P x → P y → P (x+y))
    (left : ∀ a x, P a → P (gen F x * a)) (a : Ext F V) : P a :=
  CliffordAlgebra.left_induction 0 scalar add left a

theorem cut_push (d : Dual F W) (f : V →ₗ[F] W) (a : Ext F V) :
    cut d (push f a) = push f (cut (d.comp f) a) := by
  induction a using induction with
  | scalar r =>
    rw [AlgHom.commutes,CliffordAlgebra.contractLeft_algebraMap,
      CliffordAlgebra.contractLeft_algebraMap,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | left a x h => rw [map_mul,push_gen,cut_gen,h,cut_gen,map_sub,map_smul,map_mul,push_gen]; rfl

theorem vac_push (f : V →ₗ[F] W) (a : Ext F V) : vac (push f a) = vac a := by
  induction a using induction with
  | scalar r => rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | left => simp

/-! P.3. Changing the Clifford form from zero to zero by an
alternating bilinear form gives the partial pairing operator.
The minus sign in changeForm is absorbed here, once. -/
section

structure Form (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  val : V →ₗ[F] Dual F V
  alt : ∀ x, val x x = 0

namespace Form
variable (A B : Form F V)

theorem skew (x y : V) : A.val x y = -(A.val y x) := by
  have q := A.alt (x+y)
  rw [map_add A.val,LinearMap.add_apply,map_add,map_add,A.alt,A.alt,zero_add,add_zero] at q
  exact eq_neg_of_add_eq_zero_left q

def plus : Form F V where
  val := A.val + B.val
  alt := fun x => by simp [A.alt,B.alt]

def pull (f : W →ₗ[F] V) : Form F W where
  val :=
    { toFun := fun x => (A.val (f x)).comp f
      map_add' := fun x y => by ext; simp
      map_smul' := fun a x => by ext; simp }
  alt := fun _ => A.alt _

theorem neg_zero :
    LinearMap.BilinMap.toQuadraticMap (-A.val) = (0 : QuadraticForm F V) - 0 := by
  ext x
  rw [sub_zero]
  change -(A.val x x) = 0
  rw [A.alt,_root_.neg_zero]

def C : Ext F V →ₗ[F] Ext F V :=
  CliffordAlgebra.changeForm A.neg_zero

@[simp] theorem scalar (r : F) :
    A.C (algebraMap F (Ext F V) r) = algebraMap F (Ext F V) r :=
  CliffordAlgebra.changeForm_algebraMap _ _

@[simp] theorem one : A.C 1 = 1 := CliffordAlgebra.changeForm_one _

@[simp] theorem atom (x : V) : A.C (gen F x) = gen F x :=
  CliffordAlgebra.changeForm_ι _ _

theorem expand (x : V) (a : Ext F V) :
    A.C (gen F x * a) = gen F x * A.C a + cut (A.val x) (A.C a) := by
  unfold C
  rw [CliffordAlgebra.changeForm_ι_mul,LinearMap.neg_apply,map_neg,
      LinearMap.neg_apply,sub_neg_eq_add]

theorem two (x y : V) :
    A.C (gen F x * gen F y) = gen F x * gen F y + algebraMap F _ (A.val x y) := by
  rw [A.expand,A.atom,CliffordAlgebra.contractLeft_ι]

theorem C_cut (d : Dual F V) (a : Ext F V) : A.C (cut d a) = cut d (A.C a) :=
  CliffordAlgebra.changeForm_contractLeft _ _ _

theorem combine (a : Ext F V) : (A.plus B).C a = B.C (A.C a) := by
  induction a using induction with
  | scalar => simp
  | add _ _ h k => simp only [map_add,h,k]
  | left a x h =>
    rw [expand,h,A.expand,map_add,B.expand,B.C_cut]
    change _ + cut (A.val x + B.val x) _ = _
    rw [map_add,LinearMap.add_apply,add_comm (cut (A.val x) _),add_assoc]

theorem natural (f : W →ₗ[F] V) (a : Ext F W) :
    A.C (push f a) = push f ((A.pull f).C a) := by
  induction a using induction with
  | scalar => simp
  | add _ _ h k => simp only [map_add,h,k]
  | left a x h =>
    rw [map_mul,push_gen,expand,h,expand,map_add,map_mul,push_gen,cut_push]
    rfl

end Form

end

/-! Pairing of a volume is nonzero exactly in the nonsingular
case. The argument uses only contraction and the scalar projection.
It does not divide by 2 or by a factorial. -/
section

def strip : List (Dual F V) → Ext F V →ₗ[F] Ext F V
  | [] => LinearMap.id
  | d::l => (strip l).comp (cut d)

@[simp] theorem strip_nil (a : Ext F V) : strip [] a = a := rfl

theorem strip_cons (d : Dual F V) (l : List (Dual F V)) (a : Ext F V) :
    strip (d::l) a = strip l (cut d a) := rfl

theorem strip_C (A : Form F V) (l : List (Dual F V)) (a : Ext F V) :
    strip l (A.C a) = A.C (strip l a) := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih => rw [strip_cons,strip_cons,← A.C_cut,ih]

theorem strip_gen (x : V) (a : Ext F V) (l : List (Dual F V))
    (h : ∀ m : List (Dual F V), m.length < l.length → vac (strip m a) = 0) :
    vac (strip l (gen F x * a)) = 0 := by
  induction l generalizing a with
  | nil => simp
  | cons d l ih =>
    rw [strip_cons,cut_gen,map_sub,map_smul,map_sub,map_smul,h l (by simp),smul_zero,
      ih (cut d a),sub_zero]
    intro m u
    exact h (d::m) (by simp [u])

structure Volume (a : Ext F V) : Prop where
  full : ∀ x : V, gen F x * a = 0
  norm : ∃ l : List (Dual F V), strip l a = 1

namespace Volume
variable {a : Ext F V} (v : Volume a) (A : Form F V)
include v

theorem relation (x : V) : cut (A.val x) (A.C a) = -(gen F x * A.C a) := by
  have q := A.expand x a
  rw [v.full,map_zero] at q
  exact eq_neg_of_add_eq_zero_right q.symm

theorem left (e : vac (A.C a) ≠ 0) (x : V) (z : A.val x = 0) (d : Dual F V) :
    d x = 0 := by
  have q := v.relation A x
  rw [z,map_zero,LinearMap.zero_apply,zero_eq_neg] at q
  have y := congrArg (fun b => vac (cut d b)) q
  rw [cut_gen,map_sub,map_mul,vac_gen,zero_mul,sub_zero,map_smul,smul_eq_mul,
    map_zero,map_zero] at y
  exact (mul_eq_zero.mp y).resolve_right e

theorem right (u : Function.Surjective A.val) : vac (A.C a) ≠ 0 := by
  intro e
  have y (k : ℕ) (l : List (Dual F V)) (p : l.length ≤ k) : vac (strip l (A.C a)) = 0 := by
    induction k generalizing l with
    | zero =>
      have q : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero p)
      rw [q,strip_nil]; exact e
    | succ k ih =>
      cases l with
      | nil => exact e
      | cons d l =>
        obtain ⟨x,rfl⟩ := u d
        rw [strip_cons,v.relation A,map_neg,map_neg,neg_eq_zero]
        exact strip_gen x _ _ (fun m w => ih m (by simp at p; omega))
  obtain ⟨l,w⟩ := v.norm
  have b := y l.length l le_rfl
  rw [strip_C,w,A.one,map_one] at b
  exact one_ne_zero b

end Volume

end

end NR53.Wedge
