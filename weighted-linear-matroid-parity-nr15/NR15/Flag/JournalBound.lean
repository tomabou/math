import NR15.Flag.JournalCut

/-! Budget for one restricted retirement partition. The number of cells
can be taken from the entire batch, even for an extremely short dyad.
The number of side children used is charged only within the dyad. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}

variable {x : Book F}

structure Shape (x : Book F) (n r : ℕ) : Prop where
  cap : 0 < allowance x
  depth_le : 6 * depth x ≤ allowance x
  rows_le : ∀ t < depth x, (listAt x t).1 ≤ r
  bound : r ≤ n
  probes_le : (probes x).1 ≤ n
  thin : min (probes x).1 r ≤ allowance x * allowance x

theorem fewer (x : Book F) (w k : ℕ) :
    (targets (x,w,k)).1 ≤ (listAt x (w*k)).1 := size _

namespace Accounts
variable (v : Accounts x S)

theorem within (u : Census x) (p : 0 < w) (g : w*k+w ≤ depth x) :
    ∑ d ∈ S, (v.restrict u p g).marks d ≤ v.total (w*k) w := by
  unfold total mass
  rw [sum_comm (s:=range w)]
  apply sum_le_sum
  intro d _
  let I := range (v.length (w*k) w d)
  have h : Set.InjOn (v.index (w*k) d) I := by
    intro a _ b _ e
    exact Nat.add_left_cancel e
  have q : I.image (v.index (w*k) d) ⊆ range w := by
    intro i b
    obtain ⟨j,z,rfl⟩ := mem_image.mp b
    exact mem_range.mpr (v.bound d (mem_range.mp z))
  apply le_trans _ (sum_le_sum_of_subset q)
  rw [sum_image h]
  exact le_rfl

theorem valid [DecidableEq D] (u : Census x) (e : Shape x n h)
    (p : 0 < w) (g : w*k+w ≤ depth x)
    (c : 0 < (probes x).1) (r : 0 < (targets (x,w,k)).1) :
    Replay.Valid (input (x,w,k)) n S.card (v.total (w*k) w) := by
  have l := (fewer x w k).trans (e.rows_le _ (by omega : w*k < depth x))
  exact (v.restrict u p g).permit
    ⟨c,r,e.probes_le,l.trans e.bound,e.cap,
     (min_le_min le_rfl l).trans e.thin,(Nat.mul_le_mul_left 6 (by omega : w ≤ depth x)).trans e.depth_le⟩
    le_rfl (v.within u p g)

end Accounts
end NR15.Flag.Journal
