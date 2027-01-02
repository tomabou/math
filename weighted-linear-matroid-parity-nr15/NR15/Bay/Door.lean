import NR15.Bay.Arrival
import NR53.TieLabFeedHandoff
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
variable {x : Attempt F c}


open NR15.Root.High.Logbook
namespace Return
variable (a : Return δ k x)
abbrev request := Feed.receive (page x) a.board

theorem first : IdentityAt a.q.z.τ a.request := by
  obtain ⟨C,π,j⟩ := a.q.z.e.filed
  have b := a.r.receipt
  exact ⟨j.length,rfl,rfl,b.holds.names,b.holds.mask.one,fun _ _ => rfl,
    fun _ => rfl,fun _ => j.head _⟩

theorem ready : SortedAt (wide₁ x) (rank₁ x) a.request := by
  have b := a.r.receipt
  refine a.first.sort b.bound ?_
  intro i
  change readColors (wide₁ x) a.table i = true ↔ i.val < rank₁ x
  rw [b.tint]
  exact decide_eq_true_iff

theorem tip : Root.High.tips a.frame := by
  apply final_label (pack:=a.pack)
  unfold pack Feed.repaired
  rw [refolded_eq]
  rfl

theorem priority (u : ℕ) : Window.Preferred a.hub (Restart.serial a.request) u :=
  ⟨a.posted.rank.num,fun pivot => a.posted.valid.begin_order a.posted.rank pivot u⟩

theorem store {g : Grid F} (h : Window.Displays (wide₁ x) a.hub g) :
    Window.Stored a.hub g := by
  obtain ⟨n,τ,C,s,m,_⟩ := a.complete.1.shared
  refine ⟨?_,a.complete.2.1,?_⟩
  · rw [show Window.axes a.hub = wide₁ x from a.after.1]
    exact h
  rw [Window.axes,show a.hub.1.1.1.1.1 = n from m.filed.length]
  exact m.filed.trace.depth

theorem fit : Restitch.Slim.Fits (Feed.station (page x) a.board) := by
  have b := a.posted
  have z : Feed.PostOK (page x) a.board := b.sound
  exact ⟨rfl,z.good,Restitch.Slim.nested_at (y:=copy a.request) b.sound,
    b.valid.root_facts b.rank.priority,b.valid.legal.2,b.valid.legal.1⟩
end Return


end NR15.Bay
