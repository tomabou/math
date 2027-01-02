import NR53.TieLabStockIdleReply
import NR53.TieLabStockIssue
import NR53.InitLabPeriodReverseSearch
import NR53.InitLabPeriodIdlePivots
import NR53.RobinCargoFile

/-! A search without a support drop actually returns empty labels and preserves the visible answer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {pile : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}
open NR53.Branched.UpperFile Ordinary Recovery.Extract Substitute.Pool
variable {u₀ : Mem ℕ} {y₀ : Tableau F} {r : ℕ} {l : Answer} {b : Addr}
  {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {k₀ : ℕ}
  {e₀ : ↥(chosen r l.2) → Fin n} {v : Recovery.Extract.Readout F} {o : NR53.Interval.Request F}
  {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}
open Packing
variable {opt : ℕ × ℕ × Bool} {machine : Stock.Engine F k₀ δ}
  {q : Selection r} {ℓ : Layout m q n} {T₁ : Set (Fin n)}
open NR53.Interval
variable {N₀ K₀ : ℕ} {E₀ E₁ Z : Selection m} {a₀ : Stock.Launch F}
open Rack
variable {B₀ : ℕ} {Ω : Form F (Fin n → F)}
variable {A₂ : Mat F r m} {cost : Fin m → ℤ} {D₂ : Prices r e}
variable {z₀ : Depot F} {P₀ : G → FamilyOut F (Fin n)}
  {g₁ : ↥(chosen r l.2) → Fin n}
  {τ : Reprice.Task (Ordinary.Name m (chosen r l.2)) n}
  {S₁ T₂ : Selection r} {J₁ J₂ : Selection m}
  {f₁ : ↥S₁ → Fin n} {d₁ : IndexStack F}
open scoped symmDiff
variable {r₀ : ℕ} {v' : Recovery.Extract.Readout F}
namespace Served
variable (service₀ : Served R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d machine Q₀ v)

section

include service₀

variable (stall : ¬(chosen r v.2.2).card < (chosen r l.2).card)
include stall

theorem idle_labels {j : ℕ} (h : j ≤ m+n) : chosen j v.1.2.2.2 = ∅ := by
  rw [service₀.visible.names h,service₀.no_labels stall]
  ext
  simp [Recovery.Book.blank,Substitute.Pool.noneChosen]

theorem idle_rows : chosen r v.2.2 = chosen r l.2 :=
  Finset.eq_of_subset_of_card_le service₀.subset (le_of_not_gt stall)

theorem idle_pairs : chosen m v.2.1 = chosen m l.1 := by
  rw [service₀.picked (Nat.le_add_right m n),service₀.idle_labels stall (Nat.le_add_right m n)]
  ext
  simp [Finset.mem_symmDiff]

theorem idle_short : (cargo opt.1 n m r (noBook c) x₀ y₀ b u₀ l v).short = true := by
  change (decide (usedLabels (m+n) v.1 ≤ 4*opt.1^8) &&
    decide ((chosen r l.2).card - (chosen r v.2.2).card ≤ opt.1^8)) = true
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,decide_eq_true ?_⟩
  · rw [usedLabels,service₀.idle_labels stall le_rfl]
    simp
  rw [service₀.idle_rows stall]
  simp

theorem idle_price (j : ℕ) : Bound.Reversal.Priced k₀ j opt.1
    (cargo opt.1 n m r (noBook c) x₀ y₀ b u₀ l v).short
    (Packing.dispatch (order (start c x₀ d r l b.2.2 opt))) :=
  ⟨rfl,fun h => (Bool.false_ne_true (h.symm.trans (service₀.idle_short stall))).elim⟩

end

/-! Prove the empty response has valid compressed storage charged with zero selected labels. -/
section

include service₀

open Phys.Reader.Collect.Splitter Postorder.Split.Pages

set_option maxHeartbeats 1100000 in
theorem idle_physical [NeZero n] (w : Background n N d r₀ c x₀)
    (stall : ¬(chosen r v.2.2).card < (chosen r l.2).card)
    (u : Wave.Stock (actual n m r c x₀ y₀ b u₀ l v) (columns n x₀)
      (Uncut.thin (c.strip x₀)).2 (Roll.depth (Roll.layer (c.strip x₀))) r₀ N)
    (away : Refill.Partners X.zone) {μ : Fin n → Fin n}
    (ask : Wave.Requesting (actual n m r c x₀ y₀ b u₀ l v) false X μ root π
      (axisPrice n x₀) (columns n x₀) P A₀ (matrixForm D₀.form)
      ∅ (removed e₀ (chosen r v.2.2))) :
    (cargo opt.1 n m r (noBook c) x₀ y₀ b u₀ l v).Sound r₀ H d N := by
  obtain ⟨size,dispatch₀,_,stature,_⟩ :=
    service₀.source.send w service₀.multiple service₀.solved
  have ready := ask.ready
  have empty : Rescan.Period.singles (removed e₀ (chosen r v.2.2)) = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr ?_
    intro i
    rw [singles_mem,removed_iff,service₀.idle_rows stall]
    simp
  erw [empty] at ready
  obtain ⟨allowed,el,nop⟩ := ready.idle_pivots u away ask.scope
  refine ⟨size,⟨dispatch₀.lower,dispatch₀.clipped,dispatch₀.width,dispatch₀.rank⟩,
    allowed,u.depth,LocalPath.shallow el.valid stature,[],el,?_,Nat.zero_le _⟩
  change (Flip.build (actual n m r c x₀ y₀ b u₀ l v).flipArg).2.1.1 =
    0 + ((chosen r l.2).card - (chosen r v.2.2).card)
  rw [nop, service₀.idle_rows stall]
  simp

end

end Served

end NR53.Branched.Rescan.Period.Stock
