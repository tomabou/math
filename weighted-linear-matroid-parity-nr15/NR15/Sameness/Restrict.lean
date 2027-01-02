import NR15.Pane.Equation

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

variable {Y : Set (Fin n)}
  {S₀ : Set (Ext F (Fin n → F))}
  {N₀ : Module.End F ((Fin n → F) × Module.Dual F (Fin n → F))}

theorem complete (h : Radius.Stamp Y L g p S₀ t₀ N₀) (l : Y ⊆ L)
    (u : Wedge.Legal p s H₀) : Bound p p (shift (g.chain (paired H₀)) (proj Y)) t₀ := by
  have k := h.degree.bound.conj (pair_bound u)
  rw [Set.inter_eq_self_of_subset_right l] at k
  rw [shift_chain g (paired H₀),← add_zero t₀]
  exact k

theorem limit (h : Radius.Stamp Y L g p S₀ t₀ N₀) (l : Y ⊆ L)
    (u : Wedge.Legal p s H₀) (z : 0 ≤ t₁)
    (a : Bound p p (shift (g.chain (paired H₀)) (proj Y)) t₁) : t₀ ≤ t₁ := by
  by_cases m : 0 < t₀
  · rw [shift_chain g (paired H₀)] at a
    have k := a.unconj (pair_bound u)
    rw [mul_zero,add_zero,← Set.inter_eq_self_of_subset_right l] at k
    exact h.degree.compare (h.wet m).nz k
  omega

structure Comparable (A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (H₀ H₁ : Form F (Fin n → F)) (D G : Matrix (Fin n) (Fin n) F)
    (root : Fin n → Fin n) : Prop where
  unit : IsUnit G
  pair : Internal root G
  link : Pulls D (mat A₁) (Gauge.relabel (mat A₀) G)
  chart : physical (forestForm H₁ A₁) = transport G (physical (forestForm H₀ A₀))

end NR15.Sameness
