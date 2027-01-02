import NR15.Bridge.Height
import NR15.Parity.Read
import NR15.Bridge.Pair
import NR15.Bridge.Rate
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

variable {c₁ : Fin n → Fin n}
theorem restricted (g : Labels.Exchange A L c a₀ J K T M₀ N₀)
    (z : Link a₁ e φ G D B B₀ H H₀) (f : ∀ i, e (a₁.leg i) = a₀.leg i)
    (u : Built b₀ α₀ π₀ q₀ s₀ P₀ B₀)
    (m₀ : Spin.physical (forestForm H₀ B₀) = N₀)
    (a : Height.Away α₀ (a₀.cuts T)) 
    (w : weight q₀ (a₀.cuts T) = 2*NR53.cost L.price (S \ T))
    (d : Aligned a₁ α) (k : Kept κ.Known b 0 α π q s P B)
    (j : κ.count = α.nodes) (o : ∀ i, s i % 2 = 1)
    (r : Blank α H) (sub : ∀ i j, α.together i j → c₁ i = c₁ j)
    (n : Parity.Respond H₀ (a₀.cuts T) q₀ H (φ.comp (colsMap D)) q c₁)
    (v : BaseForm A K T a₁ (Spin.physical (forestForm H B)))
    (r₁ : Rates a₁ K (markedCost c J) L ρ) (r₂ : Rates a₁ K (markedCost c K) L π) :
    ∃ X, X.Perm (a₁.order (J ∆ K)) ∧ Height.Limited κ α X (56*((J ∆ K).card:ℤ)+8) := by
  have b := k.clean.built
  obtain ⟨X,x,y⟩ := Labels.ordered d b (J ∆ K)
  have t := Labels.fixed (g.before.exchange g.tie) r₁ v d b
  have s : Height.Safe α B H ρ := fun Y a l =>
    not_ne_iff.mp fun e => l.not_ge (t _ a ((Height.reading b rfl Y).mp e))
  obtain ⟨one,two⟩ := inverse g r₁ d b f x y
  refine ⟨X,y,Height.certificate k j ?_⟩
  intro cut h
  have main := Parity.charge k o x h r s n sub ((z.test u b m₀ a y).mpr one)
    (fun Y t => by
      obtain ⟨_,py⟩ := Labels.select d b t.pick
      exact not_ne_iff.mp (fun e => two Y t ((z.test u b m₀ a py).mp e)))
  rw [Labels.value r₂ y,sum_congr rfl (fun i b => Labels.changed (c:=c) i b),
    sum_add_distrib,sum_neg_distrib,fee_sum,symmDiff_symmDiff_cancel_left,sum_const,nsmul_eq_mul,
    w,Height.excess,y.length_eq,Labels.size] at main
  have h₀ := g.tie.exactCost
  rw [slack_formula g.tie.sub] at h₀
  omega


end NR15.Bridge
