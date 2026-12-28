import GMP.Queries.Anchor.Affine
import GMP.Queries.Anchor.Charges
import GMP.Queries.Anchor.Potential

/-!
# A paid comparison graph with an arbitrary child

The descriptor in the invariant refers to mathematical properties
of the rows at the opening. It is not a record stored at runtime.
The physical state stores the three scale parameters, both sorted
directories and the network with a child.
-/

namespace GMP.Queries.Anchor

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)

structure Guide (A : Type) (d : ℕ) where
  C : ℕ
  L : ℕ
  H : ℕ
  K : ℕ
  seed : Entry A d → Prop
  cuts : Cuts
  fuel : Fuel

abbrev Board := Scale × Directory
abbrev Node (a d : ℕ) (A S : Type) :=
  Board × Bridge.Data a (Item A) (Tuple (d+1)) S

variable {A S Y : Type} {a d k b u c : ℕ} {E : Bridge.Config} {t : Test a d A Y}
  {R : Account (Row (Item A)) S} {g : Guide A d}
  {s : Node a d A S} {x : Multiset (Row (Item A))} {p : Handler (Row (Item A)) S}
  {rate : ℕ → ℕ}

def Guide.scale (g : Guide A d) : Scale := (g.L,g.H,g.K)

def Guide.insert (g : Guide A d) (c q : ℕ) (v : Fuel) : Guide A d :=
  {g with cuts := extra g.cuts c q, fuel := v}

def Guide.permits (g : Guide A d) (x : Multiset (Entry A d)) := ∀ r ∈ x, g.seed r

def Active (E : Bridge.Config) (t : Test a d A Y) (g : Guide A d) (b u : ℕ)
    (R : Account (Row (Item A)) S) : Account (Row (Item A)) (Node a d A S) :=
  fun s x k =>
    s.1.1 = g.scale ∧ ∃ f v V j,
      Model E g.C g.L g.H g.K v s.1.2 f ∧ g.permits v ∧
      V ≤ graph s.1.2 f g.L g.H g.K v ∧ Covers s.1.2 g.L g.H V g.cuts ∧
      Bridge.Live E a t V u R s.2 x j ∧
      k = j+charge s.1.2.1 g.C g.L g.H g.fuel b

def update (z : A) (a d : ℕ) (t : Test a d A Y) (p : Handler (Row (Item A)) S) :
    Handler (Row (Item A)) (Node a d A S) :=
  fun w => frame (Bridge.route a t (defaultRow z d) p) (w.1.1,w.1.2,w.2)

theorem update_checked (sc : Scalar Bit A) (w : Works (viewTest t) rate)
    (z : A) (hp : Checked Bit p) : Checked Bit (update z a d t p) := by
  certify_cost [Bridge.route_checked (.pair .index sc) (tuple (d+1)) w (defaultRow z d) hp]

theorem update_spec (w : Works (viewTest t) rate) (pos : 0 < E.F)
    (z : A) (h : Funded p (Legal (E.capacity a)) R c) (g : Guide A d) (b u : ℕ) :
    Funded (update z a d t p) (Legal E.M) (Active E t g b u R)
      (Bridge.debit a (rate E.h) c u) := by
  refine ⟨fun l v => v.shrink l,?_⟩
  rintro s x y cmd k ⟨e,f,v,V,j,m,ok,sub,cv,a,rfl⟩ l r toggle
  obtain ⟨i,a',tm⟩ := (Bridge.route_spec w pos (defaultRow z d) h (m.fit.shrink sub) u).change
    a l r toggle
  exact ⟨_,⟨e,f,v,V,i,m,ok,sub,cv,a',rfl⟩,by simp only [update,frame]; omega⟩

end GMP.Queries.Anchor
