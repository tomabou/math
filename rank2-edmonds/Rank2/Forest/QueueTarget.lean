import Rank2.Forest.QueueMasks
import Rank2.Forest.GroupTallies

/-! Determine the components admitted to the exterior scan, before
choosing the row panels or invoking the supplementary eliminations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace QueueTarget
variable {m p : ℕ} {A : Wire} {K : Type} [Field K] [DecidableEq K]

def admit (Y : Memory m p) (k : ℕ) (i : Y.nodes) :
    Code (Both A (GroupWrite.Directory Y.nodes)) Flag :=
  .cond (.flag (Y.forest.selected i))
    (.le (.atIdx .snd i) (.number k)) (.flag false)

def run (Y : Memory m p) (k : ℕ) : Select A (Finset Y.nodes) :=
  .keep (GroupWrite.sizes Y)
    ((QueueOrder.filter (admit Y k) Finset.univ.toList).bind fun l => .send l.toFinset .fst)

theorem admitted (g : Gauge K) (x : A K) (Y : Memory m p) (k : ℕ) (i : Y.nodes) :
    Meets ((admit (A:=A) Y k i).run (height g) (x,GroupWrite.size Y))
      (decide (i ∈ Ballot.targets Y k)) 6 0 := by
  cases he : Y.forest.selected i <;>
    simp [admit,atIdx,Code.run,Meets,Run.bind,Run.pure,Run.step,GroupWrite.size,
      Ballot.target,Inner.size,he]

theorem exact_mask (g : Gauge K) (x : A K) (Y : Memory m p) (k : ℕ) :
    Selects g (run Y k) x (fun t => t = Ballot.targets Y k) (20*m) 0 := by
  have h := QueueOrder.filtered (admitted g x Y k) Finset.univ.toList
  rw [Finset.length_toList,Finset.card_univ] at h
  refine (Arrives.keep (GroupWrite.sizes_ok g x Y)
    (Arrives.bind (v:=0) (b:=0) h ?_)).weaken ?_ le_rfl
  · rintro _ _ ⟨rfl,rfl⟩
    refine Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨?_,rfl⟩
    ext i
    simp
  have hi : Fintype.card Y.nodes ≤ m := Y.cover.bound.trans (Charge.count_le _)
  omega

end QueueTarget
end Rank2.Forest
