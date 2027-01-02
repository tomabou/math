import NR15.Flag.MacroRename
import NR15.Root.MdReindex
import NR15.Root.MdFlexible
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

/-- Consistency of the relabelled slots and their table of run offsets. -/
structure Trace (n : ℕ) [NeZero n] (χ : Fin n → Bool) (κ η : Replace.Packet F)
    (e : Fin n ≃ Fin n) (D : Postorder.Split.Table) (p₀ p₁ : Mem ℕ) : Prop where
  slots : Crop.Slots e.toEmbedding (orderTag n κ) (orderTag n η)
  width : η.2.1.1 = n
  origin : Needles.Bound n χ κ D p₀
  address : ∀ k < D.1, ∀ i : Fin n, p₁ (k*n+i.val) = p₀ (k*n+(e i).val)

namespace Trace
variable (w : Trace n χ κ η e D p₀ p₁)
include w

theorem count : η.1 = κ.1 := w.slots.length
theorem zone (b : k < κ.1) (i : Fin n) : i ∈ Old.area n η k ↔ e i ∈ Old.area n κ k :=
  w.slots.zone _ b _
theorem place (b : k < κ.1) :
    (η.2.1.2 k).1 = (e.symm (Old.pin n κ k)).val :=
  w.slots.pin k b _ (by
    change (κ.2.1.2 k).1 = (e (e.symm _)).val
    rw [Equiv.apply_symm_apply]
    exact (w.origin.proper b).addr)
theorem pin (b : k < κ.1) : Old.pin n η k = e.symm (Old.pin n κ k) := by
  simp [Old.pin,w.place b]
theorem column (b : k < κ.1) (i : Fin n) : η.2.2 k i.val = κ.2.2 k (e i).val := by
  have g := w.slots.row k b i
  change rectangle η.1 n η.2.2 k i.val = rectangle κ.1 n κ.2.2 k (e i).val at g
  rw [rectangle_in _ (b.trans_eq w.count.symm) i.isLt,rectangle_in _ b (e i).isLt] at g
  exact g
theorem delta (b : k < κ.1) (i : Fin n) :
    Old.delta n η k i = Old.delta n κ k (e i) := by
  have h : (orderTag n η).col k i = (orderTag n κ).col k (e i) := w.slots.row k b i
  rw [Old.delta,Old.delta,w.pin b,Wedge.offset,Wedge.offset,h]
  simp only [Skew.axis,Pi.single_apply,Equiv.symm_apply_eq]

theorem step (b : k < κ.1) :
    Reel.step n η k = (Reel.step n κ k).submatrix e e := by
  ext i j
  simp only [Reel.step,w.pin b,changeAt,Matrix.add_apply,one_apply,vecMulVec_apply,
    Pi.single_apply,submatrix_apply,w.delta b,Equiv.apply_eq_iff_eq,Equiv.eq_symm_apply]

theorem orderly : Orderly n η := by
  have v := w.origin.tape
  constructor
  · intro k b i j a
    have u := b.trans_eq w.count
    rw [w.step u,Matrix.sub_apply,one_apply,submatrix_apply] at a
    rw [w.zone u,w.zone u]
    apply v.ordered.localAt _ u
    simpa only [Matrix.sub_apply,one_apply,Equiv.apply_eq_iff_eq] using a
  · intro k l e₀ h
    have b := h.trans_eq w.count
    rcases v.ordered.monotone _ _ e₀ b with u|u
    · exact Or.inl (fun i t => (w.zone b i).mpr (u ((w.zone (e₀.trans b) i).mp t)))
    exact Or.inr (Set.disjoint_left.mpr (fun i a c =>
      Set.disjoint_left.mp u ((w.zone b i).mp a) ((w.zone (e₀.trans b) i).mp c)))
  · intro k b
    rw [w.step (b.trans_eq w.count),isUnit_submatrix_equiv]
    exact v.ordered.unit k (b.trans_eq w.count)

theorem straight : Match.Straight n (χ ∘ e) η := by
  have v := w.origin.tape
  constructor
  · exact w.orderly
  all_goals intro k a; have b := a.trans_eq w.count
  · rw [w.place b,w.pin b]
  · rw [w.zone b,w.pin b,Equiv.apply_symm_apply]
    exact v.pivot _ b
  · rw [w.delta b,w.pin b,Equiv.apply_symm_apply]
    exact v.diag _ b
  · intro i u
    rw [w.delta b] at u
    exact (w.zone b i).mpr (v.inside _ b _ u)
  · intro i u
    rw [w.delta b] at u
    rw [w.pin b,Function.comp_apply,Function.comp_apply,Equiv.apply_symm_apply]
    exact v.color _ b _ u

end Trace
end NR15.Flag.Macro.Migrate
