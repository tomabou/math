import NR15.Tier.EcStorm
import NR15.Root.MdCycleScene
import NR15.Flag.MZShelf
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Relaunch
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Root.Slice NR15.Root.Needles
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H a b : ℕ} [NeZero n]
  {κ : Replace.Packet F} {χ : Fin n → Bool}
  {v : Mem Bool} {D : Postorder.Split.Table} {p₀ : Mem ℕ}

variable {K : Matrix (Fin n) (Fin n) F} {V : Grid F}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {ns Ns Hs as₀ bs : ι → ℕ} {ls : ι → Mem Bool}
  {ps : ι → Mem ℕ} {Ds : ι → Postorder.Split.Table} {ks : ι → Replace.Packet F}

open NR53.Nested NR53.Wedge.Spin.Deferred.Nested.Cut

open NR15.Root.Cargo NR15.Root.Pivot NR15.Root.Mid NR15.Digit NR15.Flag
open NR53.Branched.UpperFile NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Wedge.Recover
variable {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {u : NR15.Port.Data F} {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {c : Upper (Fin n)} {r ρ : Fin n → Fin n} {π τ : Fin n → ℤ}
  {s : Fin n → Bool} {Q : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {A : Form F (Fin n → F)}
  {z : Shelf F} {x : Pivot.Scroller F}

open NR53.Branched.Restart NR53.Phys.Recording
open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
open NR15.Tier.Study (span)
open NR53.Phys.Reader

variable {η : Replace.Packet F} {p₁ l w : Mem ℕ} {σ : Fin n ≃ Fin n}
    {ξ : Upper (Fin n)} {P : FamilyOut F (Fin n)}
    {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

variable {p m : ℕ} {S : Selection m} {J : Selection p} {B : Mat F m p}
  {t₁ : Branched.Layout p S n} {t₂ : Branched.Layout p S n}
  {o : NR15.Chart.Marks F}


theorem balance_along
    (h : NR15.Chart.Balance B J t₁ K)
    (q : ∀ i, t₂.leg i = σ.symm (t₁.leg i))
    (r : ∀ i, t₂.unit i = σ.symm (t₁.unit i)) :
    NR15.Chart.Balance B J t₂ (K.submatrix σ σ) := by
  intro z live
  let w := z ∘ σ.symm
  have keep (i) (x : ∀ j, i ≠ t₁.leg j) (y : ∀ j, i ≠ t₁.unit j) : w i = 0 := by
    apply live
    · intro j
      rw [q]
      exact fun b => x j (σ.symm.injective b)
    intro j
    rw [r]
    exact fun b => y j (σ.symm.injective b)
  have acts : (K.submatrix σ σ) *ᵥ z = (K *ᵥ w) ∘ σ := by
    funext i
    simp only [mulVec,dotProduct,Function.comp_apply,submatrix_apply]
    rw [← Equiv.sum_comp σ (fun j => K (σ i) j * w j)]
    simp [w]
  have lhs : z ∘ t₂.leg = w ∘ t₁.leg := by funext i; simp [w,q]
  have rhs : ((K *ᵥ w) ∘ σ) ∘ t₂.leg = (K *ᵥ w) ∘ t₁.leg := by funext i; simp [q]
  have unit₀ : NR15.Chart.units t₂ ((K *ᵥ w) ∘ σ) = NR15.Chart.units t₁ (K *ᵥ w) := by
    funext i
    simp [NR15.Chart.units,r]
  rw [acts,lhs,rhs,unit₀]
  exact h w keep

theorem chart_along
    {z₁ : Shelf F} (u : Shelf.Ok z c r ρ π τ s Q A₀ A)
    (v : Flip.Encodes z₁.board ((Spin.physical (forestForm A A₀)).submatrix σ σ) (s ∘ σ))
    (q : ∀ i, t₂.leg i = σ.symm (t₁.leg i))
    (p : ∀ i, t₂.unit i = σ.symm (t₁.unit i))
    (a : NR15.Chart.Recorded B J t₁ z.1.1 o) :
    NR15.Chart.Recorded B J t₂ z₁.1.1 o := by
  obtain ⟨m,b,g⟩ := a
  rw [same_board (x:=z.1.1) u.values] at g
  refine ⟨m,b,?_⟩
  rw [same_board (x:=z₁.1.1) v]
  exact balance_along g q p

end NR15.Root.Solo.Relaunch

