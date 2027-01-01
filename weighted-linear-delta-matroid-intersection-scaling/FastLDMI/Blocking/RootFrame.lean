import FastLDMI.Blocking.Gamut

/-! Only one representative of each matched pair lies at or below
the middle grade. The support is uniquely recovered from these
lower representatives and the selected terminals. -/

namespace FastLDMI.Blocking.Root
open LDMI Finset

variable {U K : Type} [Field K] [DecidableEq U]
    {G : Records U K} {S X Y J Q : Finset U} {d k n m : ℕ} {i j : U}

def region (G : Records U K) (S : Finset U) (k : ℕ) :=
  (S ∪ G.E).filter fun i => G.g i ≤ k

def band (G : Records U K) (S : Finset U) (k : ℕ) :=
  (S ∪ G.E).filter fun i => G.g i = k

def both (G : Records U K) (X : Finset U) := X ∪ (X ∩ G.E).image G.m

def twins (G : Records U K) (X : Finset U) := (X ∩ G.E) ∪ (X ∩ G.E).image G.m

def half (G : Records U K) (d : ℕ) (J Q : Finset U) :=
  J ∪ Q.filter fun i => G.g i ≤ d

theorem twins_sub (G : Records U K) (X : Finset U) : twins G X ⊆ G.E := by
  refine union_subset inter_subset_right ?_
  intro i m
  obtain ⟨j,h,rfl⟩ := mem_image.mp m
  exact G.paired.mem (mem_inter.mp h).2

theorem twins_pair (G : Records U K) (X : Finset U) : Paired G.m (twins G X) := by
  apply G.paired.restrict (twins_sub ..)
  intro i m
  rcases mem_union.mp m with h|h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  obtain ⟨j,a,rfl⟩ := mem_image.mp h
  rw [G.paired.inv (mem_inter.mp a).2]
  exact mem_union_left _ a

theorem split_both (h : X ⊆ region G S k) : both G X = (X ∩ S) ∪ twins G X := by
  have sub : X ⊆ S ∪ G.E := h.trans (filter_subset ..)
  ext i; simp only [both,twins,mem_union,mem_inter]
  grind

theorem both_union (G : Records U K) (X Y : Finset U) :
    both G (X ∪ Y) = both G X ∪ both G Y := by
  ext i
  simp only [both,mem_union,mem_inter,mem_image]
  grind

theorem region_succ (G : Records U K) (S : Finset U) (k : ℕ) :
    region G S (k+1) = region G S k ∪ band G S (k+1) := by
  ext i
  simp only [region,band,mem_union,mem_filter]
  grind

theorem band_disjoint (G : Records U K) (S : Finset U) (k : ℕ) :
    Disjoint (region G S k) (band G S (k+1)) := by
  simp only [disjoint_left,region,band,mem_filter]
  grind

namespace Frame
variable (b : Frame G S d)
include b

theorem start : band G S 0 = S ∧ region G S 0 = S := by
  have h (i) (a : i ∈ G.E) := b.bottom i a
  have k := b.source
  constructor <;> ext i <;>
    simp only [band,region,mem_filter,mem_union,Nat.cast_zero] <;> grind

theorem step (h : i ∈ band G S (k+1)) :
    i ∈ G.E ∧ i ∉ S ∧ G.g i = (k:ℤ)+1 ∧ G.g (G.m i) = 2*d-k := by
  obtain ⟨a,c⟩ := mem_filter.mp h
  have x : i ∉ S := by intro e; have := b.source i e; omega
  have e := (mem_union.mp a).resolve_left x
  have := G.record e
  have := b.even
  exact ⟨e,x,by omega,by omega⟩

omit [DecidableEq U] in
theorem high (r : i ∈ G.E) (h : G.g i ≤ d) : (d:ℤ) < G.g (G.m i) := by
  have := b.even
  have := G.record r
  omega

theorem choose (j : J ⊆ S) (q : Q ⊆ G.E) (a : Paired G.m Q) :
    half G d J Q ⊆ region G S d ∧
    half G d J Q ∩ S = J ∧ twins G (half G d J Q) = Q := by
  refine ⟨?_,?_,?_⟩
  · intro i t
    rcases mem_union.mp t with h|h
    · exact mem_filter.mpr ⟨mem_union_left _ (j h),by rw [b.source _ (j h)]; omega⟩
    obtain ⟨m,y⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_union_right _ (q m),y⟩
  · have e := disjoint_left.mp b.external
    ext i; simp only [half,mem_inter,mem_union,mem_filter]; grind
  have sub : half G d J Q ∩ G.E ⊆ Q := by
    intro i t
    obtain ⟨w,m⟩ := mem_inter.mp t
    have ne : i ∉ J := fun h => disjoint_left.mp b.external (j h) m
    exact (mem_filter.mp ((mem_union.mp w).resolve_left ne)).1
  apply Subset.antisymm
  · refine union_subset sub ?_
    intro i h
    obtain ⟨l,m,rfl⟩ := mem_image.mp h
    exact a.mem (sub m)
  intro i h
  by_cases x : G.g i ≤ d
  · exact mem_union_left _ (mem_inter.mpr
      ⟨mem_union_right _ (mem_filter.mpr ⟨h,x⟩),q h⟩)
  have y := G.record (q h)
  have := b.even
  exact mem_union_right _ (mem_image.mpr ⟨G.m i,mem_inter.mpr
    ⟨mem_union_right _ (mem_filter.mpr ⟨a.mem h,by omega⟩),q (a.mem h)⟩,a.inv h⟩)

theorem recover (h : X ⊆ region G S d) :
    half G d (X ∩ S) (twins G X) = X := by
  apply Subset.antisymm
  · apply union_subset inter_subset_left
    intro i m
    obtain ⟨u,g⟩ := mem_filter.mp m
    rcases mem_union.mp u with a|a
    · exact (mem_inter.mp a).1
    obtain ⟨j,k,rfl⟩ := mem_image.mp a
    obtain ⟨a,c⟩ := mem_inter.mp k
    exact False.elim ((b.high c (mem_filter.mp (h a)).2).not_ge g)
  intro i m
  obtain ⟨j,u⟩ := mem_filter.mp (h m)
  rcases mem_union.mp j with a|a
  · exact mem_union_left _ (mem_inter.mpr ⟨m,a⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_union_left _ (mem_inter.mpr ⟨m,a⟩),u⟩)

end Frame

end FastLDMI.Blocking.Root
