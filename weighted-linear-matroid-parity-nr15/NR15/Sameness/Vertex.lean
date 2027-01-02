import NR15.Sameness.Value
import NR15.Sameness.Verify
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sameness

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Ridge NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x y : Fin n} {a b root : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ κ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {f : ℕ → ℕ}
variable {χ : Fin n → Bool} {K C J G D : Matrix (Fin n) (Fin n) F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {α β : Spin.Structure (Fin n)} {π' p' : Fin n → ℤ}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ H₁ : Form F (Fin n → F)}
  {X : Type} {τ : Reprice.Task X n}
open Phys.Reader.Collect.ByOwner
variable [NeZero n]
open Matrix NR15.Leaflet
variable {D' G' J' : Matrix (Fin n) (Fin n) F} {t₀ : ℤ} {χ' : Fin n → Bool}
  {c' : Deck F n} {κ' : Replace.Packet F}
open NR15.Radius
variable {R : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {g : Spin A₀} {g' : Spin A₁} {t₁ : ℤ} {Q : FamilyOut F (Fin n)}
variable {Z Y : List (Fin n)} {r₀ : Bool} {σ : Fin n → ℤ}
  {v w : Fin n → F} {E : Ext F (Fin n → F)}
  {A B : Type} {init : Fin n → ℤ}

theorem vertex [Fintype X]
    (q : Join (Recording.label τ) (Branched.rowBits n k) c c' p p' K D G M N)
    (x₀ : Tolls τ init) (x₁ : Tolls τ (leaf c' p')) (h : ∀ i, init i ≤ leaf c p i + 8)
    (r : c.pin x = j) (e : 0 < (c.pole j).1) (v : x ≠ j) (m : D⁻¹ x i ≠ 0) :
    p' i ≤ p x + slack (leaf c p) init (part c.pin j) := by
  apply size_bound q x₀ x₁ h r e v m
  intro _ _ _ _ _ _ _ _ _ z s t g Y f
  exact z.keeps s t g q.binary f


end NR15.Sameness
