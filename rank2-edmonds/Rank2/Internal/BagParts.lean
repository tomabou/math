import Rank2.Internal.BagSide

/-! Extract the classes at the branch point from three refinements
with different excluded pairs. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bag
open Set
open scoped Classical
variable {V : Type} {E : V → V → Prop} {A B C S T : Set V}
    {f h l : V → V} {x y r i j : V}

def tie (f : V → V) (x : V) := {z | f z = f x}
def heads (f : V → V) := {x | f x = x}

@[simp] theorem mem_tie : i ∈ tie f j ↔ f i = f j := Iff.rfl
@[simp] theorem mem_heads : i ∈ heads f ↔ f i = i := Iff.rfl

def Collects (E : V → V → Prop) (f : V → V) (x y : V) :=
  ∀ S, Side E S → x ∉ S → y ∉ S → ∀ i ∈ S, ∀ j ∈ S, f i = f j

theorem Collects.rev (a : Collects E f x y) : Collects E f y x :=
  fun _ b c d => a _ b d c

structure Partition (E : V → V → Prop) (f : V → V) : Prop where
  stable : ∀ i, f (f i) = f i
  split : ∀ i, Side E (tie f i)
  touches : ∀ i, ∃ j, f j ≠ f i ∧ E (f i) j

structure Pieces (E : V → V → Prop) (x y : V) (f : V → V) : Prop extends Partition E f where
  first : ∀ i, f i = f x → i = x
  second : ∀ i, f i = f y → i = y
  gather : Collects E f x y

theorem Pieces.swap (q : Pieces E x y f) : Pieces E y x f :=
  ⟨q.toPartition,q.second,q.first,q.gather.rev⟩

theorem Pieces.first_out (q : Pieces E x y f) (h : i ≠ x) : x ∉ tie f i :=
  fun he => h (q.first i (mem_tie.mp he).symm)

theorem Pieces.second_out (q : Pieces E x y f) (h : i ≠ y) : y ∉ tie f i :=
  q.swap.first_out h

structure Roots (E : V → V → Prop) (x y r : V) : Prop where
  graph : Graph E
  xedge : E x r
  yedge : E y r
  ne : x ≠ y
  rigid : Rigid E x y r

theorem Roots.swap (q : Roots E x y r) : Roots E y x r :=
  ⟨q.graph,q.yedge,q.xedge,q.ne.symm,q.rigid.swap⟩

structure Cluster (E : V → V → Prop) (x y r : V) (f : V → V) : Prop extends Partition E f where
  roots : Roots E x y r
  xmem : f x = x
  ymem : f y = y
  rmem : f r = r
  xy : Collects E f x y
  xr : Collects E f x r
  yr : Collects E f y r

def owner (x y r : V) (f h l : V → V) (i : V) :=
  if f i = f x then x else if h i = h y then y else if l i = l r then r else f i

structure Three (E : V → V → Prop) (x y r : V) (f h l : V → V) : Prop where
  roots : Roots E x y r
  a : Pieces E y r f
  b : Pieces E x r h
  c : Pieces E x y l

theorem Pieces.disjoint (q : Rigid E x y r) (g : Graph E)
    (a : Pieces E y r f) (b : Pieces E x r h) (xy : x ≠ y) (xr : x ≠ r) (yr : y ≠ r) :
    Disjoint (tie f x) (tie h y) :=
  q.separate g (a.split _) (b.split _) rfl rfl (b.first_out xy.symm) (a.first_out xy)
    (a.second_out xr) (b.second_out yr)

theorem Three.ab (q : Three E x y r f h l) : Disjoint (tie f x) (tie h y) :=
  Pieces.disjoint q.roots.rigid q.roots.graph q.a q.b q.roots.ne
    (q.roots.graph.ne q.roots.xedge) (q.roots.graph.ne q.roots.yedge)

theorem Three.ac (q : Three E x y r f h l) : Disjoint (tie f x) (tie l r) :=
  Pieces.disjoint q.roots.rigid.rev q.roots.graph q.a.swap q.c
    (q.roots.graph.ne q.roots.xedge) q.roots.ne (q.roots.graph.ne q.roots.yedge).symm

theorem Three.bc (q : Three E x y r f h l) : Disjoint (tie h y) (tie l r) :=
  Pieces.disjoint q.roots.rigid.swap.rev q.roots.graph q.b.swap q.c.swap
    (q.roots.graph.ne q.roots.yedge) q.roots.ne.symm (q.roots.graph.ne q.roots.xedge).symm

theorem Three.at_a (q : Three E x y r f h l) (i : V) :
    owner x y r f h l i = x ↔ f i = f x := by
  have xy := q.roots.ne.symm
  have xr := (q.roots.graph.ne q.roots.xedge).symm
  have bad : f i = x → f i = f x := fun g => by rw [← g,q.a.stable]
  unfold owner
  split_ifs <;> tauto

theorem Three.at_b (q : Three E x y r f h l) (i : V) :
    owner x y r f h l i = y ↔ h i = h y := by
  have xy := q.roots.ne
  have yr := (q.roots.graph.ne q.roots.yedge).symm
  have bad : f i = y → h i = h y := by
    intro g
    have he : i = y := q.a.first i (by rw [← g,q.a.stable])
    exact congrArg h he
  have apart : f i = f x → h i ≠ h y := fun he => disjoint_left.mp q.ab he
  unfold owner
  split_ifs <;> tauto

theorem Three.at_c (q : Three E x y r f h l) (i : V) :
    owner x y r f h l i = r ↔ l i = l r := by
  have xr := q.roots.graph.ne q.roots.xedge
  have yr := q.roots.graph.ne q.roots.yedge
  have bad : f i = r → l i = l r := by
    intro g
    have he : i = r := q.a.second i (by rw [← g,q.a.stable])
    exact congrArg l he
  have apart : f i = f x → l i ≠ l r := fun he => disjoint_left.mp q.ac he
  have apart' : h i = h y → l i ≠ l r := fun he => disjoint_left.mp q.bc he
  unfold owner
  split_ifs <;> tauto

theorem Three.transfer (q : Three E x y r f h l) (ij : f i = f j) :
    owner x y r f h l i = owner x y r f h l j := by
  by_cases ix : f i = f x
  · exact ((q.at_a i).mpr ix).trans ((q.at_a j).mpr (ij.symm.trans ix)).symm
  by_cases iy : i = y
  · subst i; rw [q.a.first j ij.symm]
  by_cases ir : i = r
  · subst i; rw [q.a.second j ij.symm]
  have hx : x ∉ tie f i := fun e => ix (mem_tie.mp e).symm
  have hh := q.b.gather _ (q.a.split i) hx (q.a.second_out ir) i rfl j ij.symm
  have ll := q.c.gather _ (q.a.split i) hx (q.a.first_out iy) i rfl j ij.symm
  simp only [owner,ij,hh,ll]

end Rank2.Internal.Bag
