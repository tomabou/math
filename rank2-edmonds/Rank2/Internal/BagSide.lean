import Rank2.Internal.StarContract
import Rank2.Internal.NajiCircle

/-! Elementary uncrossing for graph splits, and the obstruction to a
three-way split at prescribed vertices. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bag
open Set Naji
variable {V : Type} {E : V → V → Prop} {A B C S T : Set V}
  {x y r : V}

structure Graph (E : V → V → Prop) : Prop where
  swap : ∀ i j, E i j ↔ E j i
  irref : ∀ i, ¬E i i
  meet : ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → ∃ i ∈ S, ∃ j ∉ S, E i j

theorem Graph.symm (q : Graph E) {i j} (e : E i j) : E j i := (q.swap i j).mp e

theorem Graph.ne (q : Graph E) {i j} (e : E i j) : i ≠ j := fun he => q.irref j (he ▸ e)

def Side (E : V → V → Prop) (S : Set V) := Rectangle E S Sᶜ

theorem Side.compl (h : Side E S) (g : Graph E) : Side E Sᶜ := by
  rw [Side,compl_compl]
  exact Rectangle.transpose g.swap h

theorem Side.single (E : V → V → Prop) (x : V) : Side E {x} := by
  rintro i rfl j hj e k rfl l hl
  exact (and_iff_right e).symm

theorem Side.union (h : Side E S) (k : Side E T) (g : Graph E)
    (hh : (S ∩ T).Nonempty) : Side E (S ∪ T) := by
  by_cases hs : ∃ i ∈ S, ∃ j ∉ S ∪ T, E i j
  case neg =>
    push Not at hs
    intro i hi j hj e x hx y hy
    have ti := hi.resolve_left fun h => hs i h j hj e
    rcases hx with hx|hx
    · exact iff_of_false (hs x hx y hy) fun q => hs x hx j hj q.1
    exact k i ti j (fun h => hj (.inr h)) e x hx y (fun h => hy (.inr h))
  by_cases ht : ∃ i ∈ T, ∃ j ∉ S ∪ T, E i j
  case neg =>
    push Not at ht
    intro i hi j hj e x hx y hy
    have si := hi.resolve_right fun h => ht i h j hj e
    rcases hx with hx|hx
    · exact h i si j (fun h => hj (.inl h)) e x hx y (fun h => hy (.inl h))
    exact iff_of_false (ht x hx y hy) fun q => ht x hx j hj q.1
  obtain ⟨a,ha,b,hb,e⟩ := hs
  obtain ⟨c,hc,d,hd,f⟩ := ht
  obtain ⟨i,hi,j,hj,q⟩ := g.meet (S ∩ T) hh ⟨b,fun h => hb (.inl h.1)⟩
  have cross : ∃ z ∉ S ∪ T, E i z := by
    by_cases js : j ∈ S
    · have jt : j ∉ T := fun h => hj ⟨js,h⟩
      exact ⟨d,hd,((k c hc d (fun a => hd (.inr a)) f i hi.2 j jt).mp q).1⟩
    exact ⟨b,hb,((h a ha b (fun a => hb (.inl a)) e i hi.1 j js).mp q).1⟩
  obtain ⟨z,hz,iz⟩ := cross
  apply Rectangle.of_factor (fun x => E x z) (E i)
  intro x hx y hy
  rcases hx with hx|hx
  · exact h i hi.1 z (fun a => hz (.inl a)) iz x hx y (fun a => hy (.inl a))
  · exact k i hi.2 z (fun a => hz (.inr a)) iz x hx y (fun a => hy (.inr a))

theorem Side.sdiff (h : Side E S) (k : Side E T) (g : Graph E)
    (hh : (T \ S).Nonempty) : Side E (S \ T) := by
  have he : (Sᶜ ∩ T).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := hh
    exact ⟨x,hx',hx⟩
  simpa [sdiff_eq] using (((h.compl g).union k g he).compl g)

structure Cover (E : V → V → Prop) (x y r : V) (A B C : Set V) : Prop where
  left : Side E A
  right : Side E B
  middle : Side E C
  first : x ∈ A
  second : y ∈ B
  last : r ∈ C
  lr : Disjoint A B
  lm : Disjoint A C
  rm : Disjoint B C
  cover : ∀ i, i ∈ A ∨ i ∈ B ∨ i ∈ C

theorem Cover.swap (h : Cover E x y r A B C) : Cover E y x r B A C :=
  ⟨h.right,h.left,h.middle,h.second,h.first,h.last,h.lr.symm,h.rm,h.lm,fun i => by
    have := h.cover i; tauto⟩

theorem Cover.rev (h : Cover E x y r A B C) : Cover E x r y A C B :=
  ⟨h.left,h.middle,h.right,h.first,h.last,h.second,h.lm,h.lr,h.rm.symm,fun i => by
    have := h.cover i; tauto⟩

def Rigid (E : V → V → Prop) (x y r : V) := ∀ A B C, ¬Cover E x y r A B C

theorem Rigid.swap (h : Rigid E x y r) : Rigid E y x r :=
  fun A B C e => h B A C e.swap

theorem Rigid.rev (h : Rigid E x y r) : Rigid E x r y :=
  fun A B C e => h A C B e.rev

theorem Rigid.separate (h : Rigid E x y r) (g : Graph E) (a : Side E A) (b : Side E B)
    (xa : x ∈ A) (yb : y ∈ B) (xb : x ∉ B) (ya : y ∉ A) (ra : r ∉ A) (rb : r ∉ B) :
    Disjoint A B := by
  rw [disjoint_left]
  intro i ia ib
  apply h A (B \ A) (A ∪ B)ᶜ
  refine ⟨a,b.sdiff a g ⟨x,xa,xb⟩,(a.union b g ⟨i,ia,ib⟩).compl g,xa,
    ⟨yb,ya⟩,fun he => he.elim ra rb,?_,?_,?_,?_⟩
  · exact disjoint_left.mpr fun i e f => f.2 e
  · exact disjoint_left.mpr fun i e f => f (.inl e)
  · exact disjoint_left.mpr fun i e f => f (.inr e.1)
  · intro i
    simp; tauto

variable {m : ℕ} {D : Fin m → Fin m → Prop} {u1 u2 u3 : Fin m}
theorem of_breach {x y r : Fin m} (g : Graph D) (xr : D x r) (yr : D y r) (xy : ¬D x y)
    (h : Cut.Breach D x y r) : Rigid D x y r := by
  intro A B C c
  have ar := disjoint_left.mp c.lm.symm c.last
  have br := disjoint_left.mp c.rm.symm c.last
  have cx := disjoint_left.mp c.lm c.first
  have cy := disjoint_left.mp c.rm c.second
  have ay := disjoint_left.mp c.lr.symm c.second
  have exits (i : Fin m) (hi : i ∈ A) (j : Fin m) (hj : j ∉ A) (e : D i j) : D y j := by
    have xj := ((c.left x c.first r ar xr i hi j hj).mp e).2
    rcases (c.cover j).resolve_left hj with jb|jc
    · have yx := ((c.right y c.second r br yr j jb x (disjoint_left.mp c.lr c.first)).mp
        (g.symm xj)).2
      exact (xy (g.symm yx)).elim
    · have hy := c.middle r c.last x cx (g.symm xr) j jc y cy
      exact g.symm (hy.mpr ⟨g.symm xj,g.symm yr⟩)
  obtain ⟨X,hx,hx',-, -,en,u,hu,t,-,yt,f⟩ := h
  have eq : X ∩ A = X := hx _ inter_subset_left ⟨x,hx',c.first⟩ (by
    intro i hi j hj e
    exact ⟨hj,Classical.byContradiction fun n => en j hj (exits i hi.2 j n e)⟩)
  have ia := (show X ∩ A ⊆ A from inter_subset_right)
  rw [eq] at ia
  have ta : t ∉ A := fun ht => xy (((c.left x c.first r ar xr t ht y ay).mp (g.symm yt)).2)
  exact f (c.left x c.first r ar xr u (ia hu) t ta)

end Rank2.Internal.Bag
