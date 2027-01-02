import NR15.Bridge.History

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

variable [NeZero n]
open NR53.Phys.Reader
theorem History.receipt (t : History τ A L c J K q' W C)
    (g : BasisMove (Branched.layout τ) G)
    (f : Repair.Carries q' (evalAt n z.1.1.1.2) D)
    (y : Pulls D W' (Gauge.relabel W G))
    (h : readable n x = transport G C)
    (b : Middle.Receipt τ A (markedCost c K) L K l v d k z x)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) R W')
    (r₀ : readable n x = Uncut.change R W')
    (ex : Exterior (currentPin n z) (evalAt n z.1.1.1.2) R)
    (r₁ : Rates (Branched.layout τ) K (markedCost c J) L ρ) :
    ∃ X α, X.Perm ((Branched.layout τ).order (J ∆ K)) ∧
      Height.Limited (orderTag n (slips z)) α X (56*((J ∆ K).card:ℤ)+8) := by
  obtain ⟨α,m⟩ := detach (congrArg Prod.fst b.width) b.typed u b.separate b.leaf
    b.aligned_colors r₀
  have a := m.archived u b.separate b.typed ex r₀ b.aligned_colors b.twin
  obtain ⟨Y,E,U,d₀,v₀,_⟩ := m.saved
  obtain ⟨P,B,H,d₁,v₁,c₀,v₂⟩ := a.stored
  have eq : mat B = W' := (Old.final_basis d₁.taped a.length).symm.trans
    ((Old.final_basis d₀.taped m.size).trans v₀)
  obtain ⟨C',side,k,w,_⟩ := b.holds.form
  have v₃ : BaseForm A K T (Branched.layout τ) (Spin.physical (forestForm H B)) := by
    rw [v₂,same_board w]
    exact k
  rw [← eq] at y
  obtain ⟨X,e₀,w⟩ := t.limited g f y (v₂.trans h) a.sites d₁ a.length (sign_odd _)
    c₀ v₁ v₃ r₁ b.holds.cost
  exact ⟨X,α,e₀,w⟩


end NR15.Bridge
