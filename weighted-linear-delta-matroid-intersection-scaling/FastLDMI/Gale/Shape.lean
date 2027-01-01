import FastLDMI.Arms.Route.Solved

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b w x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R : List (Site V K)}

/-! Real selections are unions of a hub and exactly one arm in each
occupied star. The second form is local and is stable under cutting
the family between whole stars. -/

def Shape (h : V → V) (s : Finset V) :=
  ∀ i ∈ s, h i ∈ s ∧ ∃! j, j ∈ s ∧ h j = h i ∧ h j ≠ j

def arms (h : V → V) (s : Finset V) := s.filter fun i => h i ≠ i

omit [Fintype V] in
theorem shape (v : ∀ i, h (h i) = h i) (e : Distinct h d) : Shape h (spread h d) := by
  obtain ⟨a,b⟩ := distinct_iff.mp e
  intro i m
  obtain ⟨j,n,w⟩ : ∃ j ∈ d, h j = h i := by
    rcases spread_mem.mp m with ⟨j,n,rfl⟩|n
    · exact ⟨j,n,(v j).symm⟩
    exact ⟨i,n,rfl⟩
  refine ⟨spread_mem.mpr (.inl ⟨_,n,w⟩),j,
    ⟨spread_mem.mpr (.inr n),w,fun g => b j n (g.symm ▸ n)⟩,?_⟩
  rintro k ⟨y,z,r⟩
  rcases spread_mem.mp y with ⟨l,_,rfl⟩|p
  · exact (r (v l)).elim
  exact a p n (z.trans w.symm)

omit [Fintype V] in
theorem Shape.pack (x : Shape h s) (v : ∀ i, h (h i) = h i) :
    Distinct h (arms h s) ∧ spread h (arms h s) = s := by
  constructor
  · refine distinct_iff.mpr ⟨?_,fun i _ p => (mem_filter.mp p).2 (v i)⟩
    intro i n j m e
    obtain ⟨l,p⟩ := mem_filter.mp n
    obtain ⟨k,q⟩ := mem_filter.mp m
    exact (x i l).2.unique ⟨l,rfl,p⟩ ⟨k,e.symm,q⟩
  ext i
  rw [spread_mem]
  constructor
  · rintro (⟨j,m,rfl⟩|m)
    · exact (x j (mem_filter.mp m).1).1
    exact (mem_filter.mp m).1
  intro m
  by_cases e : h i = i
  · obtain ⟨j,⟨n,w,p⟩,_⟩ := (x _ m).2
    exact .inl ⟨_,mem_filter.mpr ⟨n,p⟩,w.trans e⟩
  exact .inr (mem_filter.mpr ⟨m,e⟩)

omit [Fintype V] in
theorem Shape.even (x : Shape h s) (v : ∀ i, h (h i) = h i) : s.card % 2 = 0 :=
  (x.pack v).2 ▸ (x.pack v).1.even

omit [Fintype V] [DecidableEq V] in
theorem Shape.none (h : V → V) : Shape h ∅ := fun _ x => (notMem_empty _ x).elim

omit [Fintype V] in
theorem Shape.meet (x : Shape h s) (v : ∀ i, h (h i) = h i) (l : Whole h t) :
    Shape h (s ∩ t) := by
  intro i m
  obtain ⟨n,g⟩ := mem_inter.mp m
  obtain ⟨b,j,⟨k,p,e⟩,u⟩ := x i n
  exact ⟨mem_inter.mpr ⟨b,l _ g _ (v i)⟩,j,⟨mem_inter.mpr ⟨k,l _ g _ p⟩,p,e⟩,
    fun _ a => u _ ⟨(mem_inter.mp a.1).1,a.2⟩⟩

omit [Fintype V] in
theorem Shape.join (x : Shape h s) (y : Shape h t)
    (n : ∀ i ∈ s, ∀ j ∈ t, h i ≠ h j) : Shape h (s ∪ t) := by
  intro i m
  rcases mem_union.mp m with a|b
  · obtain ⟨p,j,⟨k,l,v⟩,u⟩ := x _ a
    exact ⟨mem_union_left _ p,j,⟨mem_union_left _ k,l,v⟩,fun _ z =>
      u _ ⟨(mem_union.mp z.1).resolve_right (fun g => n _ a _ g z.2.1.symm),z.2⟩⟩
  obtain ⟨p,j,⟨k,l,v⟩,u⟩ := y _ b
  exact ⟨mem_union_right _ p,j,⟨mem_union_right _ k,l,v⟩,fun _ z =>
    u _ ⟨(mem_union.mp z.1).resolve_left (fun g => n _ g _ b z.2.1),z.2⟩⟩


end
end FastLDMI.Gale
