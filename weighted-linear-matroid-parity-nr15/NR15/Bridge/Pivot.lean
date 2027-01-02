import NR15.Bridge.History
import NR53.FileMotion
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

variable {x₀ : Tableau F} {l₀ : Ordinary.Answer}
theorem exchange (b : Holds A (markedCost c J) L J S a₀ d v l x₀)
    (u : NR53.Feasible A (markedCost c J) L J S) (n : Root.NoNeutral A (markedCost c J) L J S)
    (k : Masks l₀ K T) (t : Tight A (markedCost c J) L J S K T) :
    ∃ M₀, Labels.Exchange A L c a₀ J K T M₀
      (readable m (replace (revision m r p v l l₀ x₀))) := by
  obtain ⟨C,s,f,g,_⟩ := b.form
  obtain ⟨B,y,j,_⟩ := f.pivot b.cost t
  have h := Flip.correct (b.names.valid b.mask k f g t) y j.alt
  rw [same_board h]
  exact ⟨C,u,n,f,t,(Labels.pivot f t b.cost y).1⟩

theorem charge_deleted (b : Holds A w L J S a₀ d v l x₀)
    (k : Masks l₀ K T) (t : Tight A w L J S K T)
    {t₀ : Replace.Packet F}
    (a : Archived (a₀.restrict t.sub) α₀ q₀ (replace (revision m r p v l l₀ x₀)) true t₀)
    (h : Height.Away α₀ (a₀.cuts T)) :
    weight q₀ (a₀.cuts T) = 2*NR53.cost L.price (S \ T) := by
  apply Labels.inverted (V:=J ∆ K) b.cost
  intro i e
  rw [a.other i (h i e)]
  exact congrFun (b.names.negate b.mask k x₀.2) i


end NR15.Bridge
