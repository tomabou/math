import FastLDMI.TS2.Compress.Optimal

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Compress

open Port
open Star (unitVec target)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {B : Matrix V V K} {f y x b : V → K} {p r h i j : V}
    {t d J R : Finset V} {s : Slots V} {w : V → ℕ}

variable {β X : Matrix V V K} {u v : Record V K} {k : V} {D E : Finset V}

def Top (s : Slots V) (h : V) (w : V → ℕ) (B : Matrix V V K) (f : V → K)
    (J : Finset V) := Wing s h J ∧ Wide B (Compress.room s h J) f ∧
  ∀ E, Wing s h E → Wide B (room s h E) f → score w E ≤ score w J

theorem Wing.score (z : Wing s h J) (l : p ∉ Rim s h) (w : V → ℕ) :
    Compress.score w (insert p J) = w p + Compress.score w J :=
  sum_insert (fun m => l (z.subset m))

theorem Wing.core (z : Wing s h J) (l : r ∈ R) :
    insert r J ⊆ Core s h R := by
  intro i m
  rcases mem_insert.mp m with rfl|a
  · exact mem_union_right _ l
  exact mem_union_left _ (z.subset a)

theorem Wing.unit (z : Wing s h J) (v : s.Total B f) (l : r ∉ Rim s h) :
    s.Success B f (insert r J) (unitVec K r) ↔ Wide B (Compress.room s h J) f := by
  rw [z.split v.toValid l,unit_iff v.alt (fun m => l (z.room v.toValid m))]

namespace Skeleton
variable (a : Skeleton s h R w B f β)
include a

theorem tap (g : Optimal s w B f (Core s h R) k u) (e : r ∈ R)
    (z : Wing s h J) (y : Wide B (Compress.room s h J) f) :
    ∃ i ∈ u.indices, u.vector i r ≠ 0 ∧ w r + score w J ≤ score w (u.pick i) := by
  have l := a.fresh _ e
  obtain ⟨i,m,n,c⟩ := g.best _ (z.core e) _ ((z.unit a.toTotal l).mpr y)
  rw [z.score l] at c
  exact ⟨i,m,by simpa [Star.unit_dot] using n,c⟩

theorem top (g : Optimal s w B f (Core s h R) k u) (e : r ∈ R)
    (m : i ∈ u.indices) (z : u.vector i r ≠ 0)
    (mx : ∀ j ∈ u.indices, u.vector j r ≠ 0 → score w (u.pick j) ≤ score w (u.pick i)) :
    Top s h w B f ((u.pick i).erase r) := by
  have l := a.fresh _ e
  have q := (g.exact _ m _).mpr
    (show unitVec K r ⬝ᵥ u.vector i ≠ 0 by simpa using z)
  obtain ⟨J,v,b⟩ := peel (g.valid _ m) (unit_mem a.toValid l q) l
  rw [b] at q ⊢
  rw [erase_insert (show r ∉ J from fun j => l (v.subset j))]
  refine ⟨v,(v.unit a.toTotal l).mp q,?_⟩
  intro E t u
  obtain ⟨j,n,d,e'⟩ := a.tap g e t u
  have x := mx j n d
  rw [b,v.score l] at x
  exact Nat.le_of_add_le_add_left (e'.trans x)

end Skeleton

end Compress

end
end FastLDMI.TS2
