import FastLDMI.TS2.Compress.Score
import FastLDMI.TS2.Glue.Rule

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

structure Priority (D : Finset V) (w t : V → ℕ) : Prop where
  pos : ∀ i ∈ D, 0 < t i
  packed : ∀ i ∈ D, ∀ v, 0 < v → v < t i → ∃ j ∈ D, t j = v
  smaller : ∀ i ∈ D, t i ≤ w i
  higher : ∀ i ∈ D, ∀ j ∈ D, w i < w j → t i < t j

theorem Optimal.used (g : Optimal s w B f univ k u) (a : s.Total B f)
    (i) (m : i ∈ u.indices) : u.pick i ≠ ∅ := by
  obtain ⟨y,h⟩ := g.free a (unitVec K i)
  have t : y ⬝ᵥ u.vector i ≠ 0 := by
    rw [dotProduct_comm,h i m]
    simp
  have n := nonempty_of_test ((g.exact i m _).mpr t)
  intro e
  simp [e] at n

theorem Optimal.score (g : Optimal s s.height B f univ k u) (a : s.Total B f)
    (i) (m : i ∈ u.indices) :
    0 < Compress.score s.height (u.pick i) ∧
      Compress.score s.height (u.pick i) ≤ Fintype.card V := by
  have n : s.Allowed (u.pick i) := ⟨by rw [a.all];exact subset_univ _,g.valid i m⟩
  exact ⟨sum_pos (fun _ h => price_pos a.toValid n h) (nonempty_iff_ne_empty.mpr (g.used a i m)),
    score_max a.toValid n⟩

theorem weighted (g : Optimal s s.height B f univ k u) (a : s.Total B f)
    (r : Priority u.indices (score s.height ∘ u.pick) u.height) :
    Glue.Weighted k s B f u := by
  have legal (i) (m : i ∈ u.indices) : s.Allowed (u.pick i) :=
    ⟨by rw [a.all];exact subset_univ _,g.valid i m⟩
  refine ⟨⟨by simp [g.indices],r.pos,r.packed,g.free a,?_,g.orth,legal,g.used a,?_,
    fun i m y _ => g.exact i m y,?_⟩,g.indices,r.smaller⟩
  · intro i m j n
    exact (n (by rw [a.all]; exact mem_univ _)).elim
  · intro d _ y h
    obtain ⟨i,m,p,_⟩ := g.best d (subset_univ _) _ h
    exact ⟨i,m,p⟩
  intro i m d n b z y h
  have x := score_strict a.toValid (legal _ m) n b z
  obtain ⟨j,q,v,w⟩ := g.best d (subset_univ _) _ h
  exact ⟨j,q,r.higher i m j q (x.trans_le w),v⟩

end Compress

end
end FastLDMI.TS2
