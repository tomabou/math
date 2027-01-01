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

def pool (s : Slots V) (i : V) := univ.filter fun j => s.hub j = s.hub i

theorem pool_max (a : s.Valid) (m : i ∈ s.usable) :
    s.height i ≤ (pool s i).card := by
  have t : range (s.height i) ⊆ (pool s i).image s.height := by
    intro j k
    obtain ⟨x,_,v,h⟩ := a.packed i m j (mem_range.mp k)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,v⟩,h⟩
  exact (card_range _).symm.le.trans ((card_le_card t).trans card_image_le)

theorem score_max (a : s.Valid) (m : s.Allowed d) :
    score s.height d ≤ Fintype.card V := by
  have pd : (↑d : Set V).PairwiseDisjoint (pool s) := by
    intro i mi j mj n
    apply disjoint_left.mpr
    intro x u v
    exact n ((distinct_iff.mp m.2).1 mi mj
      ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2))
  calc
    _ ≤ ∑ i ∈ d, #(pool s i) := sum_le_sum fun _ h => pool_max a (m.1 h)
    _ = #(d.biUnion (pool s)) := (card_biUnion pd).symm
    _ ≤ _ := card_le_univ _

theorem price_pos (a : s.Valid) (m : s.Allowed d) (e : i ∈ d) : 0 < s.height i := by
  apply Nat.pos_of_ne_zero
  intro n
  exact (distinct_iff.mp m.2).2 _ e (((a.zero i (m.1 e)).mp n) ▸ e)

theorem score_strict (a : s.Valid) (m : s.Allowed d) (n : s.Allowed E)
    (g : s.Beyond d E) (k : E ≠ d) : score s.height d < score s.height E := by
  have t : ∀ i, ∃ j, i ∈ d → j ∈ E ∧ s.hub j = s.hub i ∧ (j = i ∨ s.height i < s.height j) := by
    intro i
    by_cases h : i ∈ d
    · obtain ⟨j,e,l⟩ := g _ h
      exact ⟨j,fun _ => ⟨e,l⟩⟩
    exact ⟨i,fun r => (h r).elim⟩
  choose j h using t
  have sub : d.image j ⊆ E := by
    intro v q
    obtain ⟨i,mi,rfl⟩ := mem_image.mp q
    exact (h _ mi).1
  have inj : Set.InjOn j ↑d := by
    intro i u k v l
    exact (distinct_iff.mp m.2).1 u v
      (by rw [←(h _ u).2.1,←(h _ v).2.1,l])
  have l (i) (mi : i ∈ d) : s.height i ≤ s.height (j i) := by
    rcases (h _ mi).2.2 with e|e
    · rw [e]
    exact e.le
  by_cases e : d.image j = E
  · unfold score
    rw [←e,sum_image inj]
    apply sum_lt_sum l
    by_contra! u
    apply k
    rw [←e]
    exact image_congr (fun i m => ((h _ m).2.2).resolve_right (not_lt.mpr (u i m))) |>.trans image_id
  apply lt_of_le_of_lt (b := score s.height (d.image j))
  · unfold score; rw [sum_image inj]
    exact sum_le_sum l
  obtain ⟨x,mi,ni⟩ := not_subset.mp (fun t => e (Subset.antisymm sub t))
  have q : 0 < score s.height (E \ d.image j) :=
    sum_pos (fun i v => price_pos a n (mem_sdiff.mp v).1)
      ⟨x,mem_sdiff.mpr ⟨mi,ni⟩⟩
  unfold score at *
  rw [←sum_sdiff sub]
  omega

end Compress

end
end FastLDMI.TS2
