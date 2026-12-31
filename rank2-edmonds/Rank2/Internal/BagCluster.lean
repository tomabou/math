import Rank2.Internal.BagParts
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bag
open Set
open scoped Classical
variable {V : Type} {E : V → V → Prop} {f h l : V → V}
    {x y r i j : V}

theorem Three.transfer_b (q : Three E x y r f h l) (ij : h i = h j) :
    owner x y r f h l i = owner x y r f h l j := by
  by_cases iy : h i = h y
  · exact ((q.at_b i).mpr iy).trans ((q.at_b j).mpr (ij.symm.trans iy)).symm
  by_cases ir : i = r
  · subst i; rw [q.b.second j ij.symm]
  have hy : y ∉ tie h i := fun e => iy (mem_tie.mp e).symm
  exact q.transfer (q.a.gather _ (q.b.split i) hy (q.b.second_out ir) i rfl j ij.symm)

theorem Three.transfer_c (q : Three E x y r f h l) (ij : l i = l j) :
    owner x y r f h l i = owner x y r f h l j := by
  by_cases ir : l i = l r
  · exact ((q.at_c i).mpr ir).trans ((q.at_c j).mpr (ij.symm.trans ir)).symm
  by_cases iy : i = y
  · subst i; rw [q.c.second j ij.symm]
  have hr : r ∉ tie l i := fun e => ir (mem_tie.mp e).symm
  exact q.transfer (q.a.gather _ (q.c.split i) (q.c.second_out iy) hr i rfl j ij.symm)

theorem Three.out (q : Three E x y r f h l) (a : owner x y r f h l i ≠ x)
    (b : owner x y r f h l i ≠ y) (c : owner x y r f h l i ≠ r) :
    owner x y r f h l i = f i := by
  have h1 := mt (q.at_a i).mpr a
  have h2 := mt (q.at_b i).mpr b
  have h3 := mt (q.at_c i).mpr c
  simp [owner,h1,h2,h3]

theorem Three.out_class (q : Three E x y r f h l) (a : owner x y r f h l i ≠ x)
    (b : owner x y r f h l i ≠ y) (c : owner x y r f h l i ≠ r) :
    tie (owner x y r f h l) i = tie f i := by
  ext j
  rw [mem_tie,mem_tie]
  refine ⟨fun e => ?_,q.transfer⟩
  rw [← q.out a b c,← e]
  exact (q.out (by rwa [e]) (by rwa [e]) (by rwa [e])).symm

theorem Three.cluster (q : Three E x y r f h l) : Cluster E x y r (owner x y r f h l) := by
  have a := (q.at_a x).mpr rfl
  have b := (q.at_b y).mpr rfl
  have c := (q.at_c r).mpr rfl
  have xa := q.roots.graph.ne q.roots.xedge
  have yb := q.roots.graph.ne q.roots.yedge
  refine ⟨⟨?_,?_,?_⟩,q.roots,a,b,c,?_,?_,?_⟩
  · intro i
    by_cases ha : owner x y r f h l i = x
    · rw [ha,a]
    by_cases hb : owner x y r f h l i = y
    · rw [hb,b]
    by_cases hc : owner x y r f h l i = r
    · rw [hc,c]
    rw [q.out ha hb hc]
    exact (q.transfer (q.a.stable _)).trans (q.out ha hb hc)
  · intro i
    by_cases ha : owner x y r f h l i = x
    · rw [show tie (owner x y r f h l) i = tie f x by ext; simp only [mem_tie,ha,q.at_a]]
      exact q.a.split x
    by_cases hb : owner x y r f h l i = y
    · rw [show tie (owner x y r f h l) i = tie h y by ext; simp only [mem_tie,hb,q.at_b]]
      exact q.b.split y
    by_cases hc : owner x y r f h l i = r
    · rw [show tie (owner x y r f h l) i = tie l r by ext; simp only [mem_tie,hc,q.at_c]]
      exact q.c.split r
    rw [q.out_class ha hb hc]
    exact q.a.split i
  · intro i
    by_cases ha : owner x y r f h l i = x
    · rw [ha]; exact ⟨r,by rw [c]; exact xa.symm,q.roots.xedge⟩
    by_cases hb : owner x y r f h l i = y
    · rw [hb]; exact ⟨r,by rw [c]; exact yb.symm,q.roots.yedge⟩
    by_cases hc : owner x y r f h l i = r
    · rw [hc]; exact ⟨x,by rw [a]; exact xa,q.roots.graph.symm q.roots.xedge⟩
    obtain ⟨j,hj,ej⟩ := q.a.touches i
    refine ⟨j,?_,by rw [q.out ha hb hc]; exact ej⟩
    change j ∉ tie (owner x y r f h l) i
    rw [q.out_class ha hb hc]; exact hj
  · exact fun S hS hx hy i hi j hj => q.transfer_c (q.c.gather S hS hx hy i hi j hj)
  · exact fun S hS hx hy i hi j hj => q.transfer_b (q.b.gather S hS hx hy i hi j hj)
  · exact fun S hS hx hy i hi j hj => q.transfer (q.a.gather S hS hx hy i hi j hj)

def Discrete (f : V → V) := ∀ i, f i = i

theorem Partition.singles (q : Partition E f)
    (h : ∀ S, Side E S → S.Subsingleton ∨ Sᶜ.Subsingleton) (i : V)
    (hs : ¬(tie f i)ᶜ.Subsingleton) : f i = i :=
  ((h _ (q.split i)).resolve_right hs) (q.stable i) rfl

theorem Pieces.singles (q : Pieces E x y f) (hx : x ≠ y)
    (h : ∀ S, Side E S → S.Subsingleton ∨ Sᶜ.Subsingleton) : Discrete f := by
  intro i
  by_cases ix : i = x
  · subst i; exact q.first _ (q.stable _)
  by_cases iy : i = y
  · subst i; exact q.second _ (q.stable _)
  exact q.toPartition.singles h i (fun ht => hx (ht (q.first_out ix) (q.second_out iy)))

theorem Pieces.small (q : Pieces E x y f) (hf : Discrete f)
    {S : Set V} (hs : Side E S) (hx : x ∉ S) (hy : y ∉ S) : S.Subsingleton := by
  intro i hi j hj
  exact (hf i).symm.trans ((q.gather S hs hx hy i hi j hj).trans (hf j))

theorem primes (q : Graph E) (a : Pieces E y r f) (b : Pieces E x r h)
    (c : Pieces E x y l) (xy : x ≠ y) (xr : x ≠ r) (yr : y ≠ r)
    (sz : 5 ≤ Nat.card V) :
    Naji.Prime E ↔ Discrete f ∧ Discrete h ∧ Discrete l := by
  constructor
  · intro p
    exact ⟨a.singles yr p.simple,b.singles xr p.simple,c.singles xy p.simple⟩
  · rintro ⟨af,bh,cl⟩
    refine ⟨q.symm,q.irref,sz,?_⟩
    intro S hs
    have ht := Side.compl hs q
    by_cases ix : x ∈ S <;> by_cases iy : y ∈ S
    · exact .inr (c.small cl ht (not_not.mpr ix) (not_not.mpr iy))
    · by_cases ir : r ∈ S
      · exact .inr (b.small bh ht (not_not.mpr ix) (not_not.mpr ir))
      · exact .inl (a.small af hs iy ir)
    · by_cases ir : r ∈ S
      · exact .inr (a.small af ht (not_not.mpr iy) (not_not.mpr ir))
      · exact .inl (b.small bh hs ix ir)
    · exact .inl (c.small cl hs ix iy)

end Rank2.Internal.Bag
