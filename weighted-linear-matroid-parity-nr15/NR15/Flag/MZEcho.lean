import NR15.Flag.MZResonate
import NR15.Flag.MZShelf
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate
open NR53 NR53.Front Finset NR53.Skew NR53.Skew.Hubs NR53.Phys
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Branched.Rescan.Period
open NR53.Packing NR53.Branched.Rescan.Period.Bound
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Root NR15.Root.Mid NR15.Flag.Glass NR15.Flag.Lobby NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n d N H M b t T : ℕ} [NeZero n]
    {S S₀ : Selection r} {s : S ⊆ S₀} {task : Reprice.Task (Ordinary.Name p S₀) n}
    {c ξ ζ : Upper (Fin n)} {f ρ : Fin n → Fin n} {π τ q : Fin n → ℤ}
    {Q P A₁ P₁ P₂ : FamilyOut F (Fin n)}
    {A₀ E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A G G₁ : Wedge.Form F (Fin n → F)}
    {z : Shelf F} {U V W : Grid F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h : Mem F} {u : Addr} {x y : Cabinet F}
    {j : Fin n → Fin n} {Y : Fin n → FamilyOut F (Fin n)}

open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR15.Flag.Rail (desk Loaded thin_desk pack)
variable {ν : Fin n → Prop} {marks : Mem Bool} {lo L C : ℕ}


open NR53.Repair.Actual.Forest Matrix NR53.Contacts.Remap
open NR15.Spur NR15.Filtered NR15.Reel NR15.Height
variable {e : Fin n ≃ Fin n} {χ : Fin n → Bool}
  {κ η : Replace.Packet F} {k l : ℕ} {i : Fin n}
  {Z R : Set (Fin n)} {lit : Mem Bool} {p₁ : Mem ℕ}

open NR15.Cedar NR53.Branched.Restitch


open NR15.Tier.Track Wedge.Spin.Crop
variable {gate gate₂ : Set (Fin n) → Prop} {Δ : Set (Fin n)}

theorem Trace.resonant (v : Trace n χ κ η e D p₀ p₁)
    (fr : UpperFrame e.toEmbedding c ξ)
    (tr : Tracks e.toEmbedding A₀ E)
    (u : Upper.Kept (Resonant gate Δ (orderTag n κ).Known) true 0 c ρ π τ (signs χ) Q A₀)
    (keep : ∀ L, gate₂ (e ⁻¹' L) → gate L) :
    ∃ P, Upper.Kept (Resonant gate₂ (e ⁻¹' Δ) (orderTag n η).Known) true 0
      ξ (turn e ρ) (π ∘ e) (τ ∘ e) (signs (χ ∘ e)) P E := by
  obtain ⟨ξ',P,E',fr',u',_,tr'⟩ := resonate_upper (ν:=turn e ρ) v.slots
    e.surjective keep u (fun i _ => e.surjective i) (Branched.sign_odd _)
    (fun i _ => e.apply_symm_apply _)
  rw [fr'.unique_target fr,tr'.same tr] at u'
  exact ⟨P,u'⟩

end NR15.Flag.Macro.Migrate
