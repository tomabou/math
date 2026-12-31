import NR53.RapidJob
import NR53.UncutThin

/-! The compressed branch reader uses only the projected stacks. Searching, jumping and producing a merged column do not depend on saved field matrices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Rapid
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
variable {w : Layer F} {l q m : ℕ}
open NR53.Phys.Uncut
variable {x : Pile F}

def stripLayer (z : Layer F) : Layer F :=
  (thinData z.1,z.2.1,fun i => thinPile (z.2.2 i))

theorem strip_slice (x : Pile F) (q : ℕ) :
    Pile.sliceAt (thinPile x) q = thinPile (Pile.sliceAt x q) := by
  unfold Pile.sliceAt
  split <;> rfl

theorem strip_tail (z : Layer F) :
    tail (stripLayer z) = stripLayer (tail z) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  change (if i < z.1.1.1 then if area z (pivot z) i then blankPile F
    else thinPile (z.2.2 i) else blankPile F) = _
  simp only [tail,isolate,stripLayer,tab,Bool.false_eq_true,ite_false]
  split_ifs <;> rfl

end NR53.Phys.Reader.Collect.Rapid
