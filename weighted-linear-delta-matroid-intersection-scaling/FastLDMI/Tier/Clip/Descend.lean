import FastLDMI.Tier.Clip.Change

/-! # Open either a physical node or a saved packet without touching hidden rows -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Tier
open Polar Arbor Traverse Inventory
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Book V K} {M N : Polar.Change V K} {Y Z : Bin V K}
  {u : Store V K} {D C : V → Prop} {v : Twig V K} {q : V → ℤ}
  {m n a b k : ℕ} {i j h : V} {l : ℤ} {f : V → K}
  {B : Bed V K} {c : V → Twig V K} {d : Disk V K}
  {x y : Traverse.State V K} {t : Policy} {w : Traverse.View V K}
  {r : Axis V} {s : Traverse.Entry V K} {α β : Fin k}
  {F : Stream.Jobs V K k} {z : Route.Locus t F}


theorem Proper.low (g : Proper m x) (u : x.m h = h) (p : ReadAt x h l w) :
    Normal m w.inner (x.part h) w.below := by
  have v := g.head u
  cases p with
  | ordinary tag mark =>
    rw [tag] at v
    cases v with
    | fork a b k => exact k
    | held a => exact (mark a).elim
  | packet tag mark disk =>
    rw [tag] at v
    cases v with
    | fork a => exact (a mark).elim
    | held a e k =>
      rw [e] at disk
      cases Option.some.inj disk
      exact k

theorem Proper.read (g : Proper m x) (v : Traverse.Opened t x a b h l w) :
    Proper m (Traverse.descend x h l w) := by
  intro i
  by_cases u : x.m i = h
  · obtain ⟨_,_,_,_,_,_,c⟩ := v.old
    have a := v.inside u
    have p : (Traverse.descend x h l w).nodes (w.below.m i) = w.below.nodes (w.below.m i) :=
      if_pos (v.sub u)
    rw [a,new_m u,p]
    exact (g.low v.fixed v.disk i u).same (c.stored i u)
      ((restored x h w.inner).sub fun _ t => t.1)
  have a := v.outside u
  have p : (Traverse.descend x h l w).nodes (x.m i) = x.nodes (x.m i) :=
    if_neg (show x.m (x.m i) ≠ h by rwa [v.valid.fixed])
  rw [a,old_m u,p]
  obtain ⟨_,_,z⟩ := v.valid.real i
  exact (g i).same z ((retained x h w.inner).sub (fun _ a b => u (a.symm.trans b)))

theorem Proper.step (g : Proper m y) (p : Route.Step t x s y) : Proper m x := by
  cases p with | openAt v => exact g.read v

theorem Proper.back (g : Proper m (z.stage k)) (p : n ≤ k) : Proper m (z.stage n) := by
  induction p using Nat.decreasingInduction with
  | self => exact g
  | of_succ j e ih => exact ih.step (z.step ⟨j,e⟩)

end
end FastLDMI.Tier
