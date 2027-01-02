import NR53.CollectJob

/-! Scalar compilation for both recursive arguments and the complete local record. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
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
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}

/-! Compilation of the complete branching routine including both child requests, stack scans, and the writes at each internal node. -/

def start (z : Layer F) : Replace.Packet F :=
  (0,(z.1.1.1,fun _ => (0,(fun _ => 0),0,0,fun _ => false)),fun _ _ => 0)

def result (z : Layer F) := walk (Roll.depth z+1) z (start z)
def extract (z : Layer F) := (result z).1
def fee (m n : ℕ) := (m:ℝ)*(2*n+8)+n+3

end NR53.Phys.Reader.Collect
