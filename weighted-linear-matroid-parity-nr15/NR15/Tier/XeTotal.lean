import NR15.Tier.WgChild
import NR15.Tier.XcAge
import NR53.TieLabRecovery
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

variable {T₀ : Finset (Fin n)} {init : Fin n → ℤ} {q : Fin n → Y}

theorem sum_push (w : IsUnit G)
    (z : ∀ i j, G i j ≠ 0 → (i ∈ T₀ ↔ j ∈ T₀))
    (d : ∀ i j, i ∈ T₀ → G i j ≠ 0 → π j ≤ p i) :
    ∑ j ∈ T₀, π j ≤ ∑ i ∈ T₀, p i := by
  obtain ⟨σ,r⟩ := perm_of_det ((Matrix.isUnit_iff_isUnit_det _).mp w).ne_zero
  have v : ∑ j ∈ T₀, p (σ j) = ∑ i ∈ T₀, p i := by
    refine sum_bij (fun i _ => σ i) (fun i h => (z _ _ (r i)).mpr h)
      (fun _ _ _ _ e => σ.injective e) ?_ (fun _ _ => rfl)
    intro i e
    exact ⟨σ.symm i,(z _ _ (r _)).mp (by rwa [σ.apply_symm_apply]),σ.apply_symm_apply _⟩
  rw [← v]
  exact sum_le_sum fun i h => d _ _ ((z _ _ (r i)).mpr h) (r i)

theorem charge_sum (w : IsUnit G) (e : Internal q G) (r : Internal color G)
    (a : Carries P p G) (v : Exact q π init P p G)
    (z : ∀ i j, q i = q j → color i = color j → (i ∈ T₀ ↔ j ∈ T₀))
    (c : ∀ i ∈ T₀, Quiet q π init i) :
    ∑ i ∈ T₀, P i = ∑ i ∈ T₀, p i := by
  refine le_antisymm (sum_push w (fun i j l => z i j (e _ _ l) (r _ _ l))
    (fun i j _ => a i j)) ?_
  apply sum_push (G:=G⁻¹)
  · exact isUnit_nonsing_inv_iff.mpr w
  · exact fun i j l => z i j (internal_inverse e _ _ l) (internal_inverse r _ _ l)
  exact fun i j h => v i j (c i h)

end NR15.Radius
