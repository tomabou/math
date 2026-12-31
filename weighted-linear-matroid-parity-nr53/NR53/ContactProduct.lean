import NR53.ContactForm

/-! P.14.3 and P.18.1. A list records the last assembled node first. The contact at a node is read before that node's own shear. No restriction to even inputs is made. -/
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
variable [DecidableEq H] {l : List H} {B₀ : Ext F (I → F) → Ext F (I → F)}
  {L : H → Matrix I I F} {P : H → Form F (I → F)} {R : H → I → I → Prop}

def emptyForm : Form F (I → F) := ⟨0,fun _ => rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem empty (x : D) : (emptyForm (F:=F) (I:=I)).C x = x := by
  induction x using Wedge.induction with
  | scalar => simp
  | add _ _ h k => simp only [map_add,h,k]
  | left _ _ h => rw [Form.expand,h]; simp [emptyForm]

theorem vac_unique (e : ∀ a, vac (C.C a) = vac (Z.C a)) : C = Z := by
  apply physical_unique
  ext i j
  have m := e (gen F (axis F i)*gen F (axis F j))
  simp only [Form.two,map_add,map_mul,vac_gen,zero_mul,zero_add,AlgHom.commutes,
    Algebra.algebraMap_self_apply] at m
  exact m

end NR53.Contacts
