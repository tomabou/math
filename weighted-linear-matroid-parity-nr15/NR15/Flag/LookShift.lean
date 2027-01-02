import NR15.Flag.LookPrior
import NR15.Flag.MZTiming
import NR15.Root.MdFlight
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR15.Flag.Lookahead
open NR53 NR53.Branched NR53.Branched.Refill NR53.Repair NR53.Repair.Actual
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Ledger.Columns
open NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Root NR15.Root.Weave NR15.Root.Slice NR15.Root.Tidy
open Matrix Finset Skew Module
open scoped Classical symmDiff
open NR15.Flag.Tail NR15.Marks NR15.Root.Solo.Relaunch
open NR15.Flag.Lobby NR53.Repair.Actual.Middle.Veil Pinnacle.Express
open NR15.Root.Mid NR15.Root.Tilt
open NR15.Root.Cargo NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open NR53.Wedge.Recover Agenda
variable {F : Type} [Field F] [DecidableEq F] {n k l o N H b M : ℕ}
  {c d : Upper (Fin n)} {μ ν : Replace.Packet F}
  {i j : Fin n} {L Λ Ξ : Set (Fin n)} {gate gate₀ : Set (Fin n) → Prop}
  {x x' a : ℕ} {g u v : Part F n}
  {p r : ℕ} {S S₀ : Selection r} {sub : S ⊆ S₀}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {leg : Layout p S n} {J K X Z Y : Selection p}
  {z m y j' : Mem Bool} {e : Fin n ≃ Fin n}

open NR15.Flag.Macro.Migrate NR53.Repair.Actual.Forest
variable [NeZero n] {D : Postorder.Split.Table} {m₀ : Mem ℕ} {t : ℕ}

/-- A gate on the reindexed table describes the old support column for column. -/
def movedGate (e : Fin n ≃ Fin n) (gate : Set (Fin n) → Prop) (L : Set (Fin n)) :=
  gate (e.symm ⁻¹' L)

theorem recover (e : Fin n ≃ Fin n) (L : Set (Fin n)) :
    e.symm ⁻¹' (e ⁻¹' L) = L := by ext; simp

theorem skip_eq (f : Flight g v e D m₀) (h : ∀ i, i ∈ L ↔ e i ∈ Λ) :
    Pinnacle.skip N H x v.bits v.shape L ↔ Pinnacle.skip N H x g.bits g.shape Λ := by
  unfold Pinnacle.skip
  rw [f.tilt,mass_equal h,Set.disjoint_left,Set.disjoint_left]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro q i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact fun t u => q ((h j).mpr t) ((hidden_eq f.shape j).mpr u)
  exact fun q i t u => q ((h i).mp t) ((hidden_eq f.shape i).mp u)

theorem Lit.shift (s : Lit N H x (layout t₀) g X J)
    (f : Flight g v e D m₀) (ok : v.Valid) (w : Weave.Strong v.shape) :
    Lit N H x (layout (Macro.Migrate.shift e t₀)) v X J := by
  refine ⟨s.visible.moved f.shape,?_⟩
  rw [axes_shift]
  exact f.hears s.heard ok w fun L => (skip_eq f (Λ:=L) (fun _ => Iff.rfl)).mp

theorem moved_due (f : Flight g v e D m₀) (gate : Set (Fin n) → Prop) (i : Fin n) :
    due n v.chart (movedGate e gate) i = due n g.chart gate (e i) := by
  unfold Pinnacle.Express.due
  have h := f.trace
  rw [h.count]
  refine sum_congr rfl ?_
  intro k z
  have t := mem_range.mp z
  have len : (v.chart.2.1.2 k).2.2.2.1 = (g.chart.2.1.2 k).2.2.2.1 := h.slots.time _ t
  have l : Old.area n v.chart k = e ⁻¹' Old.area n g.chart k := Set.ext (h.zone t)
  rw [movedGate,l,recover,len]
  rfl

theorem Prior.shift (s : Prior N H x t (layout t₀) g X J Y gate)
    (f : Flight g v e D m₀) (ok : v.Valid) (w : Weave.Strong v.shape) :
    Prior N H x t (layout (Macro.Migrate.shift e t₀)) v X J Y (movedGate e gate) := by
  refine ⟨s.stable,s.visible.moved f.shape,?_,?_,?_,?_⟩
  · exact fun _ _ h => s.down _ _ (Set.preimage_mono h)
  · intro L q
    apply (skip_eq f (Λ:=e.symm ⁻¹' L) (fun i => by simp)).mpr
    exact s.free _ q
  · rw [axes_shift]
    exact f.hears s.heard ok w (fun L => by rw [movedGate,recover];exact id)
  intro i h
  rw [axes_shift] at h
  rw [moved_due f]
  exact s.past _ h

end NR15.Flag.Lookahead

