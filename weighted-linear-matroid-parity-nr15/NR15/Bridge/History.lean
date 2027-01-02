import NR15.Bridge.Mute
import NR53.TieLabMidReceiptRelay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bridge

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}
variable [DecidableEq F]
variable {κ : Archive F (Fin n)}
open NR53.Repair NR53.Repair.Actual.Forest
variable {G : Matrix (Fin n) (Fin n) F}
open NR53.Repair.Actual NR53.Phys NR53.Wedge.Spin.Crop
variable {m : ℕ} {e : Fin n ↪ Fin m} {a₀ : Layout p S m} {a₁ : Layout p T n}
  {α₀ : Spin.Structure (Fin m)} {π₀ ρ₀ q₀ s₀ : Fin m → ℤ}
  {B₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M₀ N₀ : Matrix (Fin m) (Fin m) F} {H₀ : Form F (Fin m → F)}
  {Z₀ : List (Fin m)} {P₀ : FamilyOut F (Fin m)} {b₀ : Bool}
  {D : Matrix (Fin n) (Fin n) F}
  {W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {φ : (Fin n → F) →ₗ[F] (Fin m → F)}
variable {τ ν : Reprice.Task (Ordinary.Name p T) n}
  {v : Addr} {l : Ordinary.Answer} {d k : ℕ} {x : Tableau F}
  {z : Front.Cabinet F} {q' : Fin n → ℤ}
  {B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
open NR53.Branched.Restart
open scoped Classical
open NR53.Front NR53.Repair.Actual.Middle
variable {R : Matrix (Fin n) (Fin n) F}
  {W' : (Fin n → F) →ₗ[F] (Fin n → F)}

/-- A reusable statement about the surviving physical coordinates and old
prices. It contains no archived data on the computational side. -/
def History (τ : Reprice.Task (Ordinary.Name p T) n)
    (A : Mat F r p) (L : Prices r h) (c : Fin p → ℤ) (J K : Selection p)
    (q' : Fin n → ℤ) (W : (Fin n → F) →ₗ[F] (Fin n → F))
    (C : Matrix (Fin n) (Fin n) F) :=
  ∃ (S : Selection r) (m : ℕ) (a₀ : Layout p S m) (e : Fin n ↪ Fin m)
    (M₀ N₀ : Matrix (Fin m) (Fin m) F) (α₀ : Spin.Structure (Fin m))
    (π₀ q₀ s₀ : Fin m → ℤ) (P₀ : FamilyOut F (Fin m))
    (B₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F))
    (H₀ : Form F (Fin m → F)),
    Labels.Exchange A L c a₀ J K T M₀ N₀ ∧
    (∀ i, e ((Branched.layout τ).leg i) = a₀.leg i) ∧
    Built true α₀ π₀ q₀ s₀ P₀ B₀ ∧
    Spin.physical (forestForm H₀ B₀) = N₀ ∧ Height.Away α₀ (a₀.cuts T) ∧
    Legal q₀ s₀ H₀ ∧ weight q₀ (a₀.cuts T) = 2*NR53.cost L.price (S \ T) ∧
    (mat B₀).comp (usable F τ e) = (usable F τ e).comp W ∧
    q' = maskFee τ (q₀ ∘ e) ∧
    C = Spin.physical ((forestForm H₀ B₀).pull (usable F τ e))

theorem History.limited (t : History τ A L c J K q' W C)
    (g : BasisMove (Branched.layout τ) G)
    (f : Repair.Carries q' q D) (y : Pulls D (mat B) (Gauge.relabel W G))
    (h : Spin.physical (forestForm H B) = transport G C)
    (d : Aligned (Branched.layout τ) α) (k : Kept κ.Known b 0 α π q s P B)
    (j : κ.count = α.nodes) (o : ∀ i, s i % 2 = 1)
    (r : Blank α H) (l' : Legal q s H)
    (v : BaseForm A K T (Branched.layout τ) (Spin.physical (forestForm H B)))
    (r₁ : Rates (Branched.layout τ) K (markedCost c J) L ρ)
    (r₂ : Rates (Branched.layout τ) K (markedCost c K) L π) :
    ∃ X, X.Perm ((Branched.layout τ).order (J ∆ K)) ∧
      Height.Limited κ α X (56*((J ∆ K).card:ℤ)+8) := by
  obtain ⟨_,_,_,e,_,_,_,_,_,_,_,_,_,x,p,u,m₀,a,legal,z,i,rfl,rfl⟩ := t
  exact limit x ⟨usable_lifts F τ e,g,line i y,h⟩ p u m₀ a legal z d k j o r l'
    (usable_narrow f) v r₁ r₂


end NR15.Bridge
