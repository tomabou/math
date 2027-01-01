import FastLDMI.Arms.TJ.Cull.Apart

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I}  {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}

variable {N : I → Col I K} {x y : Col I K}
  (m : Matchup N A L φ s i x t j) (l : Last L (x.mask t) (N j) k)
  (n : k ∈ A)
include m l n

theorem pair_sum
    (q : Joined N A L φ (color A φ (φ k)) (φ k) (N (φ k)) t j (N j) w a)
    (z : Joined N A L φ s i x w a (N a) R b) :
    Partition (φ k) (fresh A φ (color A φ (φ k)) t w) (fresh A φ s w R)
      (fresh A φ s t R) := by
  have f := m.paint.fixed _ n
  have p : φ k ∈ color A φ (φ k) := mem_color.mpr (mem_roots.mp f)
  have y := (m.after_zero l n q).sep
  refine ⟨fun h => (mem_fresh.mp h).2.2.1 p,
    fun h => (mem_fresh.mp h).2.2.2 (q.left p),
    disjoint_left.mpr (fun _ h u => (mem_fresh.mp u).2.2.2 (mem_fresh.mp h).2.1),
    insert_subset ?_ (union_subset ?_ ?_)⟩
  · exact mem_fresh.mpr ⟨f,z.right (q.left p),disjoint_left.mp y.symm (q.left p),
      disjoint_left.mp (m.first_away l n) p⟩
  · intro u v
    obtain ⟨e,h,_,g⟩ := mem_fresh.mp v
    exact mem_fresh.mpr ⟨e,z.right h,disjoint_left.mp y.symm h,g⟩
  intro u v
  obtain ⟨e,h,o,g⟩ := mem_fresh.mp v
  exact mem_fresh.mpr ⟨e,h,o,fun f => g (q.right f)⟩

theorem temp_sum (v : (N j).r k ≠ 0)
    (q : Joined N A L φ ∅ k y (color A φ (φ k)) (φ k) (N (φ k)) w a)
    (z : Joined N A L φ t j (N j) w a (N a) R b) :
    Partition (φ k) (fresh A φ ∅ (color A φ (φ k)) w) (fresh A φ t w R)
      (fresh A φ s t (s ∪ R)) := by
  have f := m.paint.fixed _ n
  have p : φ k ∈ color A φ (φ k) := mem_color.mpr (mem_roots.mp f)
  have h := (m.off l).2.2
  have g := m.paint.earlier _ n
  have y := m.after_temp l n v q
  have o : Disjoint s w := by
    refine disjoint_left.mpr fun t c e => ?_
    have a := q.extra t e (notMem_empty _) (disjoint_left.mp (m.late.away n (m.off l).1) c)
    exact a.not_ge ((max_le h.le (g.trans h.le)).trans (m.late.owner c))
  refine ⟨fun a => (mem_fresh.mp a).2.2.2 p,
    fun a => (mem_fresh.mp a).2.2.2 (q.right p),
    disjoint_left.mpr (fun _ a b => (mem_fresh.mp b).2.2.2 (mem_fresh.mp a).2.1),
    insert_subset ?_ (union_subset ?_ ?_)⟩
  · exact mem_fresh.mpr ⟨f,mem_union_right _ (z.right (q.right p)),
      disjoint_left.mp o.symm (q.right p),disjoint_left.mp y.sep.symm (q.right p)⟩
  · intro u v
    obtain ⟨e,j,_,_⟩ := mem_fresh.mp v
    exact mem_fresh.mpr ⟨e,mem_union_right _ (z.right j),
      disjoint_left.mp o.symm j,disjoint_left.mp y.sep.symm j⟩
  intro u v
  obtain ⟨e,j,t,g⟩ := mem_fresh.mp v
  have a := z.extra u j t g
  exact mem_fresh.mpr ⟨e,mem_union_right _ j,
    fun p => a.not_ge ((max_le m.order (y.order.trans m.order)).trans (m.late.owner p)),t⟩

end Cull

end
end FastLDMI.Arms.TJ
