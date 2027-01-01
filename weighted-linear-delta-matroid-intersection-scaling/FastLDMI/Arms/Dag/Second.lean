import FastLDMI.Arms.Dag.First

/-! # Restoring a suspended coalition after the temporary comparison -/
open Finset
namespace FastLDMI.Arms.Dag
open Col

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Col I K} {x d : Col I K}
    {s t w r s' A L J : Finset I} {i j k a b : I} {φ : I → I}

namespace Matchup
variable (m : Matchup M A L φ s i x t j) (l : Last L (x.mask t) (M j) k)
    (n : k ∈ A)
include m l n

omit [Fintype I] in
theorem finish_temp (z : (M j).r k ≠ 0)
    (v : Joined M A L φ ∅ k ((x.mask t).difference (M j) k)
      (color A φ (φ k)) (φ k) (M (φ k)) w a)
    (u : Joined M A L φ t j (M j) w a (M a) r b) :
    Joined M A L φ s i x t j (M j) (s ∪ r) b := by
  have h := (m.off l).2.2
  have g := m.paint.earlier _ n
  have y := (u.root.ge _ (u.left m.early.mem)).trans m.order
  have e : Ratio (L \ r) (M b) (x.mask t) :=
    (u.second.follow (v.first.sub (sdiff_subset_sdiff Subset.rfl u.right))).restore u.first
  have w₁ : L \ (s ∪ r) ⊆ L \ r := sdiff_subset_sdiff Subset.rfl subset_union_right
  have q := e.mask w₁ (disjoint_left.mpr fun _ k p =>
    (mem_sdiff.mp k).2 (mem_union_right _ (u.left p)))
  refine ⟨u.root.expand m.paint m.late y q,subset_union_left,
    u.left.trans subset_union_right,q,u.first.sub w₁,?_⟩
  intro c p y₁ y₂
  rcases mem_union.mp p with o|o
  · exact (y₁ o).elim
  by_cases c₁ : c ∈ w
  · by_cases p : c ∈ color A φ (φ k)
    · rw [(mem_color.mp p).2];exact (g.trans_lt h).trans_le (le_max_left _ _)
    exact (v.extra c c₁ (notMem_empty _) p).trans_le
      ((max_le h.le (g.trans h.le)).trans (le_max_left _ _))
  have l' := (m.after_temp l n z v).order
  exact (u.extra c o y₂ c₁).trans_le
    ((max_le le_rfl l').trans (le_max_right _ _))

omit l in
theorem first_lift (v : Climb M (color A φ (φ k)) (M k) r)
    (o : Opt M L (M (φ k)) d w) :
    Opt M L (M k) d (w ∪ r) := by
  have g := m.paint.root (m.paint.fixed k n)
  exact o.lift m.paint.upper g.toClan m.paint.sub (m.paint.entry _ n) (m.paint.active _ n) v

omit l n in
theorem lift_zero
    (v : Joined M A L φ (color A φ (φ k)) (φ k) (M (φ k)) t j (M j) w a)
    (q : Climb M w (M j) s')
    (o : Opt M L x (M a) r) :
    Opt M L x (M j) (r ∪ s') :=
  (o.rev.lift m.paint.upper v.root.toClan m.paint.sub v.second m.early.reach q).rev

omit l n in
theorem lift_temp
    (v : Joined M A L φ ∅ k ((x.mask t).difference (M j) k)
      (color A φ (φ k)) (φ k) (M (φ k)) w a)
    (e : Ordinary A ((x.mask t).difference (M j) k))
    (q : Climb M w ((x.mask t).difference (M j) k) s')
    (o : Opt M L (M j) (M a) r) :
    Opt M L x (M j) (r ∪ s') :=
  ((o.rev.lift m.paint.upper v.root.toClan m.paint.sub v.first e q).rev.diff k).unmask
    m.paint.upper m.early.toClan

end Matchup
end FastLDMI.Arms.Dag
