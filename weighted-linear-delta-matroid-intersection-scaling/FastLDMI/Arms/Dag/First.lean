import FastLDMI.Arms.Dag.Join

/-! # First comparison at the last row, and the resulting second pair -/
open Finset
namespace FastLDMI.Arms.Dag
open Col

variable {I K : Type} [LinearOrder I] [Field K]
    {M : I → Col I K} {x d : Col I K}
    {s t w r A L J : Finset I} {i j k a b : I} {φ : I → I}

namespace Matchup
variable (m : Matchup M A L φ s i x t j) (l : Last L (x.mask t) (M j) k)
    (n : k ∈ A)
include m l n

theorem first_away : Disjoint (color A φ (φ k)) t :=
  (m.early.away n (m.off l).2.1).symm

theorem after_zero
    (v : Joined M A L φ (color A φ (φ k)) (φ k) (M (φ k)) t j (M j) w a) :
    Matchup M A L φ s i x w a := by
  have e := (m.off l).2.2
  have u := (m.paint.earlier k n).trans_lt e
  refine ⟨m.paint,m.late,v.root,disjoint_left.mpr ?_,
    (v.root.ge k (v.left (mem_color.mpr ⟨n,rfl⟩))).trans e.le⟩
  intro h g p
  have o := v.extra h p (disjoint_left.mp (m.late.away n (m.off l).1) g)
    (disjoint_left.mp m.sep g)
  exact o.not_ge ((max_le u.le m.order).trans (m.late.owner g))

theorem first_temp (v : (M j).r k ≠ 0)
    (z : Ordinary A ((x.mask t).difference (M j) k)) :
    Matchup M A L φ ∅ k ((x.mask t).difference (M j) k) (color A φ (φ k)) (φ k) := by
  have p := l.diff v
  refine ⟨m.paint,⟨⟨empty_subset _,by simp,by simp,z,by simp⟩,by simp [Closed],by simp,
    ?_,by simp⟩,m.paint.root (m.paint.fixed k n),disjoint_empty_left _,m.paint.earlier _ n⟩
  exact fun i e h => lt_of_le_of_ne (p.2.2 i e (.inr h))
    (fun d => h (d.symm ▸ Col.diff_zero _ v))

theorem after_temp (v : (M j).r k ≠ 0)
    (y : Joined M A L φ ∅ k d (color A φ (φ k)) (φ k) (M (φ k)) w a) :
    Matchup M A L φ t j (M j) w a := by
  have e := m.early.low k l.1 v
  refine ⟨m.paint,m.early.toHold,y.root,disjoint_left.mpr ?_,
    (y.root.ge k (y.right (mem_color.mpr ⟨n,rfl⟩))).trans e.le⟩
  intro h g p
  have o := y.extra h p (notMem_empty _) (disjoint_left.mp (m.first_away l n).symm g)
  exact o.not_ge ((max_le e.le ((m.paint.earlier _ n).trans e.le)).trans
    (m.early.owner g))

theorem finish_zero
    (v : Joined M A L φ (color A φ (φ k)) (φ k) (M (φ k)) t j (M j) w a)
    (u : Joined M A L φ s i x w a (M a) r b) :
    Joined M A L φ s i x t j (M j) r b := by
  refine ⟨u.root,u.left,v.right.trans u.right,u.first,u.root.ratio _ (u.right
    (v.right m.early.mem)),?_⟩
  have h := (m.off l).2.2
  have g := (m.paint.earlier _ n).trans_lt h
  intro y z a₁ a₂
  by_cases e : y ∈ w
  · by_cases p : y ∈ color A φ (φ k)
    · rw [(mem_color.mp p).2];exact g.trans_le (le_max_left _ _)
    exact (v.extra y e p a₂).trans_le (max_le_max g.le le_rfl)
  exact (u.extra y z a₁ e).trans_le (max_le (le_max_left _ _)
    ((m.after_zero l n v).order.trans (le_max_left _ _)))

end Matchup
end FastLDMI.Arms.Dag
