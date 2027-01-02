import NR53.ContactMask

/-! Full coordinate changes on the physical form and their matrices agree. The orientation here uses column vectors for the exterior algebra. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Contacts
open Matrix Finset Skew
variable {F I H : Type} [Field F] [Fintype I] [DecidableEq I]
  {M N A B K : Matrix I I F} {r : I → I → Prop}
open Wedge Wedge.Spin
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Symp" => (I → F) ≃ₗ[F] (I → F)
variable {C Z : Form F (I → F)} {g h : (I → F) ≃ₗ[F] (I → F)}

def axes (g : Symp) : Matrix I I F := Matrix.of fun i j => g (axis F j) i

theorem expand (x : V) : extend (axis F) x = x := by
  ext i
  exact embed_at (f:=id) Function.injective_id x i

theorem coordinates (C : Form F (I → F)) (x y : V) :
    C.val x y = x ⬝ᵥ physical C *ᵥ y := by
  rw [physical,← C.row]
  exact congrArg₂ (fun a b => C.val a b) (expand _).symm (expand _).symm

theorem physical_unique (e : physical C = physical Z) : C = Z := by
  have m : C.val = Z.val := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rw [coordinates,coordinates,e]
  cases C; cases Z
  congr

theorem axes_mul (g h : Symp) : axes (g.trans h) = axes h * axes g := by
  ext i j
  change h (g (axis F j)) i = _
  let x := g (axis F j)
  have e : ∑ k, x k • axis F k = x := expand (F:=F) x
  conv_lhs => change h x i; rw [← e,map_sum,Finset.sum_apply]
  simp only [Matrix.mul_apply,map_smul,Pi.smul_apply,smul_eq_mul,axes,of_apply,x,mul_comm]

omit [DecidableEq I] [Fintype I] in
theorem push_chain (g h : Symp) (x : D) :
    push h.toLinearMap (push g.toLinearMap x) = push (g.trans h).toLinearMap x := by
  induction x using Wedge.induction with
  | scalar => simp
  | add _ _ a b => simp only [map_add,a,b]
  | left _ _ a => simp only [map_mul,push_gen,LinearEquiv.coe_coe,LinearEquiv.trans_apply,a]

end NR53.Contacts
