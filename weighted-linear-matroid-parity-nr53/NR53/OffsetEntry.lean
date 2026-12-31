import NR53.WireOutput
import NR53.PeelForm

/-! The bilinear form of one shear or of a family of shears. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

theorem offset_entry (a : Fin n → Fin n) (c : Fin n → F) (B : Matrix (Fin n) (Fin n) F)
    (i k : Fin n) :
    offsetMap a c (axis F i) ⬝ᵥ B *ᵥ offsetMap a c (axis F k) =
      B i k + c k * B i (a k) + c i * (B (a i) k + c k * B (a i) (a k)) := by
  have scalar (i j) : axis F i ⬝ᵥ B *ᵥ axis F j = B i j := by rw [axis_dot]; exact dot_axis _ _
  rw [offset_axis,offset_axis]
  simp only [add_dotProduct,mulVec_add,dotProduct_add,smul_dotProduct,mulVec_smul,
    dotProduct_smul,scalar,smul_eq_mul]
  ring

theorem offset_single (b : Alt B) (c : Fin n → F) (j i k : Fin n) :
    singleShear j c B i k =
      offsetMap (fun _ => j) c (axis F i) ⬝ᵥ B *ᵥ offsetMap (fun _ => j) c (axis F k) := by
  rw [offset_entry,singleShear,of_apply,b.diagonal j,mul_zero,add_zero]

end NR53.Phys
