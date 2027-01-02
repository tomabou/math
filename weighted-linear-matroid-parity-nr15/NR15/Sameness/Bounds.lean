import NR15.Sameness.Join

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

namespace Join
variable (q : Join root χ c c' p p' K D G M N)
include q

private theorem group (j : Fin n) :
    ∀ i ∈ part c.pin j, ∀ k ∈ part c.pin j, c.pin i = c.pin k :=
  fun _ hi _ hk => (show c.pin _ = j from hi).trans (Eq.symm hk)

theorem left (j : Fin n) :
    Wedge.Legal (clamp (part c.pin j) p) (Branched.signs χ)
      (Pane.link c.pin (part c.pin j) q.old.alt) :=
  Pane.legal (q.group j) (fun _ _ e v => (v e).elim) q.old.graded _

theorem right (j : Fin n) :
    Wedge.Legal (clamp (part c.pin j) p') (Branched.signs χ)
      (Pane.link c'.pin (part c.pin j) q.new.alt) :=
  Pane.legal (q.group j) q.safe q.new.graded _

theorem distance (r : 0 ≤ t₀) (v : c.pin x = j)
    (m : ∀ i ∈ part c.pin j, ∀ k, D⁻¹ i k ≠ 0 → p' k ≤ p i + t₀)
    (g : root x ≠ root i) :
    |(Reach.share i c x : ℤ) - Reach.share i c' x| ≤ t₀ := by
  obtain ⟨_,_,_,_,_,_,a,b,u,y,z⟩ := q.pair j
  exact match_share z (Pane.win q.iso q.loc (q.part0 j) r q.lift m) r q.binary
    a u (q.left j) b y (q.right j) v g
end Join

end NR15.Sameness
