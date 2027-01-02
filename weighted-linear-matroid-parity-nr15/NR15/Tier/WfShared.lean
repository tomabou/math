import NR15.Tier.WfRadius
import NR15.Tier.WaShared
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


theorem clip_radius (t : Taped (orderTag n κ).Known r o α π p σ T A₀)
    (h : Closed L α) (q : Paired Y₀ α) :
    radius (Y₀ ∩ L) α ≤ radius Y₀ α := by
  induction t with
  | void | pair => exact le_rfl
  | merge a b d l r =>
    exact max_le_max (l (fun _ _ y => h _ _ (Or.inl y)) q.1)
      (r (fun _ _ y => h _ _ (Or.inr y)) q.2)
  | @raise o β π p σ T A l a₀ v h₀ H a b c d e f g i j k m =>
    have nn := (build a.built q).choose_spec.choose_spec.choose_spec.2.nonneg
    have z := not_not.mp h.no
    have y := m (fun _ _ t => h _ _ (Spin.Structure.member t)) q
    rw [radius,radius]
    split
    next x =>
      have k₁ : Divides Y₀ β.zone := by
        intro e
        rcases z with z|z
        · exact x (e.imp (fun m i a => ⟨m a,z a⟩)
            (fun d => d.mono_right Set.inter_subset_left))
        exact x (Or.inr (z.mono_right Set.inter_subset_right))
      rw [ite_eq_left k₁]
      omega
    split <;> omega
  | adjust _ _ _ a => exact a h q

end NR15.Radius

