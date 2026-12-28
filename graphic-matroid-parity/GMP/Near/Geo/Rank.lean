import GMP.Near.Geo.Order

/-!
# Bijection and merge rule for ranks
-/

namespace GMP.Near.Geo.Block

variable {u : Block} {x y : ℕ → ℕ} {i j : ℕ} {a : Key}

theorem unique (hi : member u i) (hj : member u j) (eq : place u x i = place u x j) :
    i = j := by
  by_contra ne
  rcases ordered x ne with lt|gt
  · exact ((before hi).mpr lt).ne eq
  exact ((before hj).mpr gt).ne eq.symm

theorem filled (x : ℕ → ℕ) (hi : i < length u) :
    ∃ j, member u j ∧ place u x j = i := by
  have onto : Set.SurjOn (place u x) (points u : Set ℕ) (Finset.range (length u)) := by
    apply Finset.surjOn_of_injOn_of_card_le
    · intro j hj
      exact Finset.mem_range.mpr (place_lt x (mem_points.mp hj))
    · intro i a j b eq
      exact unique (mem_points.mp a) (mem_points.mp b) eq
    rw [Finset.card_range,size]
  obtain ⟨j,hj,eq⟩ := onto (Finset.mem_range.mpr hi)
  exact ⟨j,mem_points.mp hj,eq⟩

theorem parent (hu : 0 < u.1) (x : ℕ → ℕ) (a : Key) :
    rank u x a = rank (left u) x a + rank (right u) x a := by
  have sets : below u x a = below (left u) x a ∪ below (right u) x a := by
    ext i
    simp only [Finset.mem_union,mem_below,union hu,or_and_right]
  have sep : Disjoint (below (left u) x a) (below (right u) x a) := by
    refine Finset.disjoint_left.mpr ?_
    intro i h k
    exact disjoint hu ⟨(mem_below.mp h).1,(mem_below.mp k).1⟩
  rw [rank,sets,Finset.card_union_of_disjoint sep]
  rfl

theorem singleton (hu : u.1 = 0) (x : ℕ → ℕ) (hi : member u i) : place u x i = 0 := by
  have t := place_lt x hi
  rw [length,hu,pow_zero] at t
  omega

theorem rank_congr (eq : ∀ i, member u i → x i = y i) (a : Key) :
    rank u x a = rank u y a := by
  unfold rank
  congr 1
  ext i
  rw [mem_below,mem_below]
  by_cases h : member u i
  · rw [key,key,eq i h]
  simp only [h,false_and]

theorem place_congr (eq : ∀ i, member u i → x i = y i) (hi : member u i) :
    place u x i = place u y i := by
  rw [place,place,key,key,eq i hi,rank_congr eq]

end GMP.Near.Geo.Block
