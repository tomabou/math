import NR53.HistoryAdvance
import NR53.RecoverDirect

/-! If the resolution leaves a part alone its data survive any common nonpivot price translation. A two-axis part always admits direct decoding. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Recovery Recovery.Book Wedge Wedge.Recover
open scoped Classical
open Sample
variable {n p : ℕ} {M : Finset (Fin n)} {E : Finset (Sample (Fin n))}
variable {F : Type} [Field F] [DecidableEq F] {q : Model M E} {c : Key M E}
  {pin : Fin n} {T P : Tagged F (Fin n) (Fin p)} {X L : Set (Fin n)}
  {π ρ τ : Fin n → ℤ} {B D₀ : Recovery.Book F} {W V : Set ℕ} {s : ℕ}
open Skew Skew.Hubs
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {γ : Fin n → Bool} {k j : H} {i : Fin n}
  {Q : H → Tagged F (Fin n) (Fin p)} {a : H → Slot} {Y : H → Finset (Sample (Fin n))}

namespace Entry
variable {v : Slot} {z : Sample (Fin n)} {L₀ : Finset (Sample (Fin n))}

theorem dormant (h : Entry q z L₀ T pin π τ v B W)
    (r : Realizes π τ (forget T) (stars F pin z.1))
    (b : ∃ d, ∀ i ∈ z.1, i ≠ pin → ρ i = π i + d) :
    Entry q z L₀ T pin ρ τ v B W := by
  have e : Extends pin T T π ρ z.1 z.1 :=
    ⟨Set.Subset.rfl,b,fun _ _ _ _ t _ => t⟩
  exact ⟨h.past,h.inside,fun g C l => h.plain g C l,fun t => (h.grown t).advance e r,h.bit⟩

theorem binary {id : Fin p} (b : ∀ j ∈ z.1, j ≠ pin → j = i)
    (d : Direct T id z.1) :
    Entry q z ∅ T pin π τ (Slot.single (false,id.val,i.val)) B W :=
  ⟨atom _ _,⟨empty_subset _,fun t => (notMem_empty _ t).elim⟩,
    fun _ => available.pair b d,fun t => (notMem_empty _ t).elim,
    iff_of_false Bool.false_ne_true (notMem_empty _)⟩

theorem binary_change [Fintype U] {G : R.Resolution} {f : Fin n → F} {A : Form F (Fin n → F)}
    (h : Entry q z ∅ (Q k) (R.hub k) π τ v B W)
    (t : G.together j k) (piv : G.row j pin = 1)
    (p₀ : pin ∈ z.1) (b : ∀ i ∈ z.1, D.B i pin = 0) (bit : Bool) :
    Entry q (z.1,bit) ∅ (mount G j pin f A Q) pin ρ τ
      (Slot.single (false,v.head.2.1,if (R.hub k).val = pin.val then v.head.2.2 else (R.hub k).val))
      B W := by
  obtain ⟨id,i,e,r,d⟩ := h.plain rfl B (fun _ _ => rfl)
  rw [e]
  by_cases l : R.hub k = pin
  · rw [ite_eq_left (congrArg Fin.val l)]
    have b₀ : ∀ m ∈ z.1, m ≠ pin → m = i := by rwa [← l]
    exact binary b₀ (d.forward t p₀ piv b b₀)
  rw [ite_eq_right (mt Fin.ext l)]
  have b₀ : ∀ m ∈ z.1, m ≠ pin → m = R.hub k := by
    intro m g c
    exact by_contra fun y => c ((r _ g y).trans (r _ p₀ (Ne.symm l)).symm)
  exact binary b₀ (d.forward t p₀ piv b b₀)

end Entry

end NR53.Packing
