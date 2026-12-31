import Rank2.Internal.BagCluster

/-! A bag is represented by choosing one vertex with external
neighbors from each split class. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bag
open Set Naji
open scoped Classical
variable {V I : Type} {E : V → V → Prop} {f : V → V} {σ : I → V}
    {x y r u w : V} {i j : I}

def Live (E : V → V → Prop) (f : V → V) (x : V) := ∃ y, f y ≠ f x ∧ E x y

def induce (E : V → V → Prop) (σ : I → V) (i j : I) := E (σ i) (σ j)

structure Rep (E : V → V → Prop) (f : V → V) (σ : I → V) : Prop where
  inj : Function.Injective (f ∘ σ)
  cover : ∀ x, ∃ i, f (σ i) = f x
  ready : ∀ i, Live E f (σ i)

theorem Rep.injective (q : Rep E f σ) : Function.Injective σ :=
  fun _ _ e => q.inj (congrArg f e)

theorem Partition.rep (q : Partition E f) (hi : Function.Injective σ)
    (hc : σ '' univ = heads f) : Rep E f σ := by
  have h (i : I) : f (σ i) = σ i := show σ i ∈ heads f by rw [← hc]; exact ⟨i,trivial,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro i j
    simp only [Function.comp_apply,h,hi.eq_iff]
    exact id
  · intro x
    have hx : f x ∈ heads f := q.stable x
    rw [← hc] at hx
    obtain ⟨i,-,he⟩ := hx
    exact ⟨i,(h _).trans he⟩
  · intro i
    obtain ⟨j,hj,ej⟩ := q.touches (σ i)
    rw [h] at ej
    exact ⟨j,hj,ej⟩

theorem Partition.live (q : Partition E f) (i : V) : Live E f (f i) := by
  obtain ⟨j,hj,ej⟩ := q.touches i
  exact ⟨j,by rw [q.stable]; exact hj,ej⟩

theorem Partition.row (q : Partition E f) (he : f x = f y) (hu : f u ≠ f x)
    (hx : Live E f x) (hy : Live E f y) : E x u ↔ E y u := by
  obtain ⟨i,hi,ei⟩ := hx
  obtain ⟨j,hj,ej⟩ := hy
  have yy : y ∈ tie f x := he.symm
  have jj : j ∉ tie f x := fun h => hj ((mem_tie.mp h).trans he)
  have ey := ((q.split x x rfl i hi ei y yy j jj).mp ej).1
  rw [q.split x x rfl i hi ei y yy u hu,and_iff_right ey]

theorem Partition.both (q : Partition E f) (g : Graph E)
    (hx : f x = f u) (hy : f y = f w) (hn : f x ≠ f y)
    (hu : Live E f u) (hw : Live E f w) : E x y ↔ Live E f x ∧ Live E f y ∧ E u w := by
  have side (h1 : Live E f x) (h2 : Live E f y) : E x y ↔ E u w := by
    rw [q.row hx hn.symm h1 hu,g.swap u y,q.row hy (hx ▸ hn) h2 hw,g.swap w u]
  exact ⟨fun e => ⟨⟨y,hn.symm,e⟩,⟨x,hn,g.symm e⟩,
    (side ⟨y,hn.symm,e⟩ ⟨x,hn,g.symm e⟩).mp e⟩,fun e => (side e.1 e.2.1).mpr e.2.2⟩

def Rep.at (q : Rep E f σ) (x : V) : I := Classical.choose (q.cover x)

theorem Rep.value (q : Rep E f σ) (x : V) : f (σ (q.at x)) = f x :=
  Classical.choose_spec (q.cover x)

theorem Rep.index (q : Rep E f σ) (i : I) : q.at (σ i) = i := q.inj (q.value _)

theorem Rep.eq (q : Rep E f σ) (x y : V) : q.at x = q.at y ↔ f x = f y := by
  rw [← q.inj.eq_iff]
  simp only [Function.comp_apply,q.value]

theorem Rep.edges (q : Rep E f σ) (p : Partition E f) (g : Graph E)
    (hn : q.at x ≠ q.at y) :
    E x y ↔ Live E f x ∧ Live E f y ∧ induce E σ (q.at x) (q.at y) :=
  p.both g (q.value x).symm (q.value y).symm (mt (q.eq x y).mpr hn) (q.ready _) (q.ready _)

theorem Rep.lift (q : Rep E f σ) (p : Partition E f) (g : Graph E)
    {S : Set I} (h : Side (induce E σ) S) : Side E (q.at ⁻¹' S) := by
  obtain ⟨a,b,t⟩ := Rectangle.factor h
  apply Rectangle.of_factor (fun x => Live E f x ∧ a (q.at x))
    (fun y => Live E f y ∧ b (q.at y))
  intro x (hx : q.at x ∈ S) y (hy : q.at y ∉ S)
  have hn : q.at x ≠ q.at y := fun e => hy (e ▸ hx)
  rw [q.edges p g hn,t _ hx _ hy]
  tauto

theorem Rep.small (q : Rep E f σ) (p : Partition E f) (g : Graph E)
    {S : Set I} (h : Side (induce E σ) S)
    (r : Collects E f x y) (hx : q.at x ∉ S) (hy : q.at y ∉ S) : S.Subsingleton := by
  intro i hi j hj
  apply q.inj
  exact r _ (q.lift p g h) hx hy (σ i)
    (show q.at (σ i) ∈ S by rwa [q.index]) (σ j) (show q.at (σ j) ∈ S by rwa [q.index])

theorem Cluster.simple (s : Cluster E x y r f) (q : Rep E f σ)
    (S : Set I) (h : Side (induce E σ) S) : S.Subsingleton ∨ Sᶜ.Subsingleton := by
  have g := s.roots.graph
  have k : Side (induce E σ) Sᶜ := by
    rw [Side,compl_compl]
    exact Rectangle.transpose (fun _ _ => g.swap _ _) h
  by_cases ix : q.at x ∈ S <;> by_cases iy : q.at y ∈ S
  · exact .inr (q.small s.toPartition g k s.xy (not_not.mpr ix) (not_not.mpr iy))
  · by_cases ir : q.at r ∈ S
    · exact .inr (q.small s.toPartition g k s.xr (not_not.mpr ix) (not_not.mpr ir))
    · exact .inl (q.small s.toPartition g h s.yr iy ir)
  · by_cases ir : q.at r ∈ S
    · exact .inr (q.small s.toPartition g k s.yr (not_not.mpr iy) (not_not.mpr ir))
    · exact .inl (q.small s.toPartition g h s.xr ix ir)
  · exact .inl (q.small s.toPartition g h s.xy ix iy)

theorem Cluster.four (s : Cluster E x y r f) (q : Rep E f σ) :
    ∃ z, z ≠ q.at x ∧ z ≠ q.at y ∧ z ≠ q.at r := by
  by_contra! h
  apply s.roots.rigid (tie f x) (tie f y) (tie f r)
  have neq (a b : V) (h1 : f a = a) (h2 : f b = b) (ne : a ≠ b) :
      Disjoint (tie f a) (tie f b) := by
    rw [disjoint_left]
    intro z ha hb
    exact ne (h1.symm.trans ((mem_tie.mp ha).symm.trans ((mem_tie.mp hb).trans h2)))
  refine ⟨s.split _,s.split _,s.split _,rfl,rfl,rfl,neq x y s.xmem s.ymem s.roots.ne,
    neq x r s.xmem s.rmem (s.roots.graph.ne s.roots.xedge),
    neq y r s.ymem s.rmem (s.roots.graph.ne s.roots.yedge),?_⟩
  intro i
  have he := h (q.at i)
  simp only [mem_tie]
  simp only [Ne,q.eq] at he
  tauto

end Rank2.Internal.Bag
