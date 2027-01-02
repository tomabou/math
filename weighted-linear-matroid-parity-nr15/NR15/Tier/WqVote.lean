import NR53.RestitchSync
import NR53.TieLabOldScene
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Vote
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m b l t : ℕ}
  {x y : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}
open Branched.Restitch
set_option maxHeartbeats 1000000

theorem prio {n i j : ℕ} {s : Heavy.State} {a b : Bool} (v : Heavy.Ranked n s)
    (u : i < n) (w : j < n)
    (h : Heavy.score n (Heavy.bids n s i) a ≤ Heavy.score n (Heavy.bids n s j) b) :
    s.1 i = s.1 j → a = b → s.2.1 i ≤ s.2.1 j := by
  intro e r
  simp only [Heavy.score,Heavy.bids,tab_in _ _ u,tab_in _ _ w,e,r] at h
  split at h <;> omega

def Better (x : Refill.File F) (n : ℕ) (ρ : ℕ → Fin n → ℕ) :=
  ∀ o < x.count, ∀ j : Fin n, (x.flags o).1 = j.val →
    ∀ i : Fin n, Selected x n o i →
      x.price n o i = x.price n o j → x.vectors o i.val ≠ 0 →
      extent x n i o ≤ extent x n j o ∧ (extent x n i o = extent x n j o →
        (favored x n i o → favored x n j o) ∧
        ((favored x n i o ↔ favored x n j o) → ρ o i ≤ ρ o j))

theorem better (z : Played κ L π) (w : Crop.Slots e κ (Refill.tag x m))
    (u : L ⊆ Set.range e) (f : ∀ i, e i ∈ L → x.table.2 i.val = π (e i)) :
    Better x m (archived κ e) := by
  obtain ⟨D,g,rfl,y,r⟩ := z
  have l : x.count = D.count := w.length
  have z (k) (h : k < x.count) := pass w u (r k (h.trans_eq l))
  have s (k) (h : k ≤ x.count) : Synced x (D.session g) e L k := by
    induction k with
    | zero =>
      intro i a
      exact ⟨(f i a).trans (y _ a).symm,iff_of_false id Bool.false_ne_true⟩
    | succ k ih =>
      obtain ⟨a,b⟩ := z k h
      exact b.advance u (ih (Nat.le_of_succ_le h))
  rw [archived_next]
  have t := chart l u z
  unfold Better
  intro k h j a i mem d v
  obtain ⟨a₀,b⟩ := z k h
  have eq : j = a₀ := Fin.ext (a.symm.trans b.pin)
  subst j
  have z₀ := s k h.le
  have r₀ := z₀ i (b.inner _ ((b.area i).mp mem))
  have q₀ := z₀ a₀ (b.inner _ ((b.area a₀).mp b.held))
  have y₀ := b.step i mem (r₀.1.symm.trans (d.trans q₀.1)) v
  let head := fun i => (Replace.Adaptive.guides D.arg k).2 (g (e i)).val
  change Heavy.score D.width (D.bids k (g (e i)).val) (head i) ≤
    Heavy.score D.width (D.bids k (g (e a₀)).val) (head a₀) at y₀
  have a₁ : D.bids k = Heavy.bids D.width (Heavy.prefixAt D.width D.rankInput.2 k) :=
    Heavy.stored (h.trans_eq l) D.width D.rankInput.2
  rw [a₁] at y₀
  have key := Heavy.compare (Heavy.order D.width D.rankInput.2 k)
    (g (e i)).isLt (g (e a₀)).isLt y₀
  rw [t.width_at h.le,t.width_at h.le] at key
  refine ⟨key.1,fun eq => ⟨fun hi => q₀.2.mpr ((key.2 eq).1 (r₀.2.mp hi)),fun hh => ?_⟩⟩
  have u := prio (Heavy.order D.width D.rankInput.2 k)
    (g (e i)).isLt (g (e a₀)).isLt y₀
  rw [t.width_at h.le,t.width_at h.le] at u
  exact u eq (Bool.eq_iff_iff.mpr (r₀.2.symm.trans (hh.trans q₀.2)))


end NR15.Vote
