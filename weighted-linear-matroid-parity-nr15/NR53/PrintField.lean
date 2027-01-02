import NR53.PrintLocal
import NR53.PrintPick

/-! Agreement of a stored plate with the restricted contraction and lift on all actual child outputs. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys.Reader
open Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

theorem push_agrees {z : Ext F V} (m : OnAxes L z)
    (b : ∀ i ∈ L, M (axis F i) = N (axis F i)) : push M z = push N z := by
  induction m with
  | unit => rw [map_one,map_one]
  | zero => rw [map_zero,map_zero]
  | add _ _ r s => rw [map_add,map_add,r,s]
  | scale c _ r => rw [map_smul,map_smul,r]
  | left e _ r => rw [map_mul,map_mul,r,basisElt,push_gen,push_gen,b _ e]

theorem expose {z : Ext F V} (m : OnAxes L z) :
    single j (vector j d L) (wall d L) z = d.expose j z := by
  rw [Spin.single,Plate.expose,m.form_eq (A:=wall d L) (B:=matrixForm d.alt)
    (fun _ e _ u => (wall_at e u).trans (matrix_at _ _ _).symm)]
  exact push_agrees (m.contract _) (fun _ u => lift_eq u)

theorem relation (b : Spin.Built false α π d.price s Q A₀)
    (z : α.zone = L) (v : Parallel Q (Join d.parts (centers d.pin L)))
    (u : d.Inside s j L P) :
    Related Q P (single j (vector j d L) (wall d L)) := by
  intro w x
  rw [u.raw w x]
  apply exists_congr
  intro y
  rw [← v w y]
  apply and_congr_right
  rintro ⟨_,_,e⟩
  rw [expose (z ▸ b.good.located e)]

theorem transferred (b : Spin.Built false α π d.price s Q A₀)
    (z : α.zone = L) (v : Parallel Q (Join d.parts (centers d.pin L)))
    (u : d.Inside s j L P) :
    Parallel (installed Q d.price (wall d L) j (vector j d L)) P := by
  intro w x
  rw [relation b z v u w x,installed_raw w x]

end NR53.Phys.Reader
