import NR15.Sameness.Radius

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

theorem match_share (z : Comparable A₀ A₁ H₀ H₁ D G root)
    (h : Radius.Window (clamp L p) (clamp L p') D t₀) (r : 0 ≤ t₀) (w₀ : Binary root)
    (a : Leaflet.File root c π p s J M L κ α)
    (u : Kept (Branched.orderTag n κ).Known false 0 α π (clamp L p) s P A₀)
    (b : Wedge.Legal (clamp L p) s H₀)
    (a' : Leaflet.File root c' π' p' s J' N L κ' β)
    (v : Kept (Branched.orderTag n κ').Known false 0 β π' (clamp L p') s Q A₁)
    (j₀ : Wedge.Legal (clamp L p') s H₁)
    (y : x ∈ L) (e : root x ≠ root i) :
    |(Reach.share i c x : ℤ) - Reach.share i c' x| ≤ t₀ := by
  have f := z.one h r w₀ u a.pairs b v a'.pairs j₀ (a'.zone.trans a.zone.symm)
    (a'.zone.symm ▸ y) e
  have t : Radius.Window (clamp L p') (clamp L p) D⁻¹ t₀ :=
    ⟨isUnit_nonsing_inv_iff.mpr h.unit,h.back,by rw [Matrix.inv_eq_left_inv h.forward];exact h.front⟩
  have g := (z.reverse h).one t r w₀ v a'.pairs j₀ u a.pairs b (a.zone.trans a'.zone.symm)
    (a.zone.symm ▸ y) e
  rw [← a.share x y i,← a'.share x y i,Leaflet.entire,Leaflet.entire,a.size,a'.size,abs_le]
  omega

end NR15.Sameness
