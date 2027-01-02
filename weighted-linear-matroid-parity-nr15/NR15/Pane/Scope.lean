import NR15.Pane.Matrix
import NR53.ReachSilent
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pane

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

theorem one_side (v : Internal a D) (g : Handoff.Inside L a) (w : 0 ≤ t₀)
    (m : ∀ i ∈ L, ∀ j, D i j ≠ 0 → p j ≤ p' i + t₀) :
    Radius.OneSide (clamp L p) (clamp L p') (cut L D) t₀ := by
  intro i j e
  have y := g i j (loc v L i j e)
  by_cases d₀ : i ∈ L
  · rw [at_row d₀] at e
    rw [clamp,clamp,ite_eq_left (y.mp d₀),ite_eq_left d₀]
    exact m _ d₀ _ e
  simp [clamp,d₀,mt y.mpr d₀,w]

structure Scope (L : Set (Fin n)) (M N : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  on : ∀ i ∈ L, N (axis F i) = M (axis F i)
  off : ∀ i ∉ L, N (axis F i) = axis F i

theorem scope (u : File root c π p s J M L κ α)
    (v : Kept (Branched.orderTag n κ).Known false 0 α π (clamp L p) s P A₀) :
    Scope L M (mat A₀) := by
  refine ⟨fun _ l => local_change u v l,?_⟩
  intro i l
  have m := v.clean.built.confined
  rw [u.zone] at m
  exact m.axis l

theorem rows_in (v : Internal a D) (g : Handoff.Inside L a) (m : i ∈ L) :
    Within L (Dᵀ *ᵥ axis F i) := by
  intro j e
  rw [Matrix.mulVec,dot_axis] at e
  exact (g i j (v i j e)).mp m

theorem transpose_at (m : i ∈ L) (D : Matrix (Fin n) (Fin n) F) :
    (cut L D)ᵀ *ᵥ axis F i = Dᵀ *ᵥ axis F i := by
  ext j
  simp only [Matrix.mulVec,dot_axis,transpose_apply,at_row m]

theorem transpose_off (m : i ∉ L) (D : Matrix (Fin n) (Fin n) F) :
    (cut L D)ᵀ *ᵥ axis F i = axis F i := by
  ext j
  rw [Matrix.mulVec,dot_axis,transpose_apply,outside m]
  simp [Matrix.one_apply,Skew.axis,Pi.single_apply,eq_comm]

end NR15.Pane
