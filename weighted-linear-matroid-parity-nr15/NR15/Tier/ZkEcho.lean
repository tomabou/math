import NR15.Root.MdGaze
import NR15.Tier.ZhEcho
import NR15.Tier.ZjEcho
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
  NR53.Branched.UpperFile


variable {χ : Fin n → Bool} {V₀ : Grid F}

theorem ContactsAt.gaze {r : Fin n → Fin n} {M : Form F (Fin n → F)}
    (h : Raw n χ κ D p₀)
    (q : ContactsAt κ χ (Spin.physical (forestForm M E)) V₀) :
    ∀ k < κ.1, ∀ I A, (∀ i, (orderTag n κ).zone k i ↔ i ∈ I) →
      (orderTag n κ).Readout ((orderTag n κ).motion (forestForm M E)) k I A →
        recall r κ χ V₀ k I A := by
  intro k l I A b a i x f j t d _ p
  have y := a i x j t
  have m : ¬(orderTag n κ).Seen k i j := by rintro ⟨h,e,w⟩; exact p h e w
  rw [if_neg m] at y
  refine Eq.trans ?_ y
  change V₀ i.val j.val = Spin.physical ((orderTag n κ).motion (forestForm M E) k) i j
  rw [travel h.tape _ l.le]
  exact q.hit i j _ f d ⟨l,trivial,(b _).mpr x,(b _).mpr t,
    fun k u _ a b => p k u ⟨a,b⟩⟩

end NR15.Root.Slice

