import NR15.Tier.StudyStep
import NR15.Tier.StudyTraffic
import NR15.Tier.StudyScaleRun
import NR53.TieLabFrontOptimal
/-! Ordinary digits can end with tied optima. The signed digit
witness needs strictness only when every marking leaves one cheapest
basis. Auxiliary pairs are forced and their charges cancel. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Close
open NR53 NR53.Phase NR53.Branched NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Tier.Study Finset NR53.Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {σ : ℝ} {k d : ℕ}

open Rescan.Outer

structure Ending (t : Stage F) (x : Digit.Frame F) : Prop where
  stored : Stored t.array.matrix t.charge (t.read x) x
  prepared : Snapshot.Prepared t.array.matrix t.charge (t.read x)
  sums : Sums x
  empty : (t.read x).live = ∅

namespace Ending
variable (u : Ending t x)
include u

theorem feasible : Feasible t.array.matrix (costAt t x) (t.read x).dual (take t x) ∅ := by
  have h := u.prepared.valid
  unfold Snapshot.valid at h
  rw [u.empty] at h
  exact h

theorem full : Full t.array.matrix (costAt t x) (t.read x).dual (take t x) ∅
    x.1.1 x.1.2.2.1 x.1.2.2.2 := by
  have h := u.stored.full
  rw [u.empty] at h
  exact h

theorem decoded : CompletePairs t.x.matrix (after t x) ∧
    take t x = withExtra (after t x) (extra t.a) := by
  have b := full_iff_pairs.mp u.feasible.basis
  have f : Extra.front t.x.pairs (extra t.a) (take t x) = after t x :=
    front_chosen t.x.pairs (extra t.a) x.1.1.1
  have a := (t.stamp.extension.decode b).1
  have c := forced t.stamp.extension b
  rw [f] at a c
  exact ⟨a,c⟩

theorem sound : Level.Sound (Digit.width x) (board (depot x)) := by
  obtain ⟨N,U,H,u',h',D,R,P,f,m,g,c⟩ := u.full.ready
  have e : Digit.width x = N := c.length
  rw [e]
  have o := u.stored.ordered
  unfold Branched.anchored at o
  rw [c.length] at o
  exact Level.sound c.stack.root.data o

theorem best (h : Strict t) :
    ∀ K, NR53.Completed t.array.matrix K ∅ →
      cost (costAt t x) K ≤ cost (costAt t x) (take t x) → K = take t x := by
  let v := (x.1.1.1,x.2.1,t.a.2.2)
  let w := currentCost t.x v
  have a (i : Fin t.x.pairs) : costAt t x (i.castAdd (extra t.a)) = w i :=
    front_marked (h:=extra t.a) t.x.weight x.2.1 i
  obtain ⟨J,b,z⟩ := h v
  have q := front_best t.stamp.extension a u.feasible.basis u.feasible.final_minimum.2
  have y : Extra.front t.x.pairs (extra t.a) (take t x) = J :=
    Classical.byContradiction fun n => (z _ q.1 n).not_ge (q.2 _ b)
  intro K g l
  have r := full_iff_pairs.mp g
  have j := forced t.stamp.extension r
  have k := forced t.stamp.extension (full_iff_pairs.mp u.feasible.basis)
  rw [j,k,private_cost a,private_cost a,y] at l
  have e : Extra.front t.x.pairs (extra t.a) K = J :=
    Classical.byContradiction fun n => (z _ (t.stamp.extension.decode r).1 n).not_ge
      (le_of_add_le_add_right l)
  exact j.trans ((congrArg (fun W => Extra.encode W (univ : Selection (extra t.a)))
    (e.trans y.symm)).trans k.symm)

theorem complete (h : Strict t) : Tier.Study.Completed t x := by
  refine ⟨⟨u.stored,u.prepared,?_⟩,u.sums,u.empty⟩
  rw [u.empty]
  intro K g
  apply u.best h K g.basis
  have e := g.exactCost
  change cost (costAt t x) K + _ + _ - (cost (costAt t x) (take t x) + _ + _) = 0 at e
  omega

end Ending
end NR15.Digit.Close
