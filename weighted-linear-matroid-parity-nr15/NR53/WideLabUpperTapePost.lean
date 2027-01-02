import NR53.WideLabUpperTapeOld
import NR53.PostFinal

/-! The existing postorder engine reads the visible slots of a contracted forest. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
namespace Upper
variable {c d₀ : Upper I} {ρ ρ' φ φ' : I → I}
variable {W : List I} {H K : Form F (I → F)} {Δ : Set I}
variable {J₀ J₁ C : Form F (I → F)} {R₀ R₁ : FamilyOut F I}
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {σ : Session F I}
open scoped Classical
open NR53.Postorder NR53.Nested
variable {j₀ : NR53.Postorder.Job F} {e : I ≃ Fin j₀.width}

theorem Kept.again (u : Kept (WrittenAt (j₀.session e)) r o c ρ π p s P₀ A₀) :
    Kept (j₀.next e).Known r o c ρ π p s P₀ A₀ := by
  induction u with
  | real h => exact .real (Job.again h)
  | cut d a n g w => exact .cut d a n g w
  | merge _ _ d a b => exact .merge a b d
  | raise _ a b c d f g h i j k u => exact .raise u a b c d f g h i j (Job.written k)
  | adjust _ a b c => exact .adjust c a b

structure Attached (j₀ : NR53.Postorder.Job F) (e : I ≃ Fin j₀.width) (r : Bool)
    (c : Upper I) (ρ : I → I) (π p s : I → ℤ) (P₀ : FamilyOut F I)
    (A₀ : Op) (A : Form F V) (Δ : Set I) : Prop where
  tape : Kept (j₀.archive e).Known r 0 c ρ π p s P₀ A₀
  length : j₀.count = c.nodes
  readable : Readable j₀ e π Δ (forestForm A A₀)
  odd : ∀ i, s i % 2 = 1
  same : c.uniform s
  legal : Legal p s A
  cross : ∀ i k, c.full.together i k → A.val (axis F i) (axis F k) = 0

variable (d₁ : Attached j₀ e r c ρ π p s P₀ A₀ A Δ)
include d₁

omit [DecidableEq F] in
theorem Attached.masks : j₀.shape.Sound := by
  have u := d₁.tape.taped.span
  rw [zero_add,← d₁.length] at u
  exact NR53.Postorder.sound u

theorem Attached.known : Taped (ReadyAt (j₀.session e) Δ) r 0 c ρ π p s P₀ A₀ :=
  d₁.tape.prepare d₁.cross (d₁.readable.feed d₁.masks)

end Upper
end NR53.Wedge.Spin.Deferred
