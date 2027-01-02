import NR15.Sameness.Measure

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

theorem Comparable.bound (z : Comparable A₀ A₁ H₀ H₁ D G root)
    (h : Radius.Window p p' D t₀) (r : 0 ≤ t₀)
    (u : Built false α π p s P A₀) (t : respects root α) (b : Wedge.Legal p s H₀)
    (v : Built false β π' p' s Q A₁) (w : respects root β) (j₀ : Wedge.Legal p' s H₁)
    (y : Complete root Y) (l : Y ⊆ α.zone) (l' : Y ⊆ β.zone) :
    radius Y α ≤ radius Y β + 2*t₀ := by
  obtain ⟨g,_,_,_,k⟩ := Radius.build u (old_paired t y)
  obtain ⟨f,_,_,_,k'⟩ := Radius.build v (old_paired w y)
  have m := complete k' l' j₀
  exact limit k l b (by have := k'.nonneg; omega)
    (z.measure (g:=g) (g':=f) h u.confined.one v.confined.one y m)

theorem Comparable.one (z : Comparable A₀ A₁ H₀ H₁ D G root)
    (h : Radius.Window p p' D t₀) (r : 0 ≤ t₀) (w₀ : Binary root)
    (u : Kept (Branched.orderTag n κ).Known false 0 α π p s P A₀)
    (t : respects root α) (b : Wedge.Legal p s H₀)
    (v : Kept (Branched.orderTag n κ').Known false 0 β π' p' s Q A₁)
    (w : respects root β) (j₀ : Wedge.Legal p' s H₁)
    (l : β.zone = α.zone) (y : x ∈ β.zone) (e : root x ≠ root i) :
    shared κ x i 0 α.nodes ≤ shared κ' x i 0 β.nodes + t₀ := by
  obtain ⟨Z,f,a,c,r',m⟩ := shared_cut w₀ v.taped w y e
  have v₁ := z.bound h r u.clean.built t b v.clean.built w j₀ r' (by rw [← l];exact f) f
  have v₂ := shared_lower u.taped a c
  omega

end NR15.Sameness
