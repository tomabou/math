import GMP.Time.Search.AtlasClaim

/-!
# Every current interval has the right predecessor payload
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

open Parcel

structure Indexed (s : Store) (N : ℕ) (p : Tree) (f : Directory) : Prop where
  locate : ∀ e, Valid N e → p.leaf (f e).2 ∧ regionAt s p (f e).2 e
  owns : ∀ i, p.leaf i → Owner s f i (p.shape i)

variable {f : Directory} {v : Canopy.Plan} {M : Multiset ℕ}

theorem Indexed.start (g : GMP.Near.Physical s N K H) (a : 0 < K) (d b : ℕ) :
    Indexed s N (Canopy.root K d b) (fun _ => (1,1)) := by
  let r := Canopy.root K d b
  have l := initial s a H d b
  have atRoot {x : ℕ} := l.whole (e:=x) g
  refine ⟨fun x h => ⟨⟨l.proper.at_root,rfl⟩,atRoot h⟩,?_⟩
  intro i u x h
  have eq : i = 1 := by
    have w : 0 < i ∧ i < 2 := u.1
    omega
  subst i
  have q := l.valid 1 l.proper.at_root
  obtain ⟨_,m⟩ := mark g q h
  have lo := (q.range g (m.self g q).1).1
  have hx := q.range g h
  have hi : Parcel.start s (r.shape 1) x ≤ 1 :=
    first g q h (atRoot ⟨by decide,g.positive⟩) hx.1
      (fun y a b => atRoot ⟨a,b.trans hx.2⟩)
  exact Prod.ext (le_antisymm lo hi) rfl

namespace Indexed

variable (g : GMP.Near.Physical s N K H) (l : Tiling s K H p) (t : Indexed s N p f)
    (u : p.leaf i) (b : Balanced s K H (p.shape i) M v.1)
include g l t u b

theorem previous (h : p.leaf j) (n : i ≠ j) :
    Owner s (filled f s p.count v.1) j (p.shape j) := by
  intro e he
  apply stable (t.owns _ h e he)
  intro x m a d
  obtain ⟨q,v,_,w⟩ := mem_claims.mp m
  have one := (w.self g (b.valid q v)).1
  have two := (span_start g (l.valid j h.1) he d a).1
  exact (n ((t.owns _ u).overlap (t.owns _ h) (b.inside _ v _ one) two)).elim

theorem installed {j : ℕ} (h : j < 5) :
    Owner s (filled f s p.count v.1) (p.count+j) (part v.1 j) := by
  intro e he
  obtain ⟨lo,m⟩ := mark g (b.valid _ h) he
  have z := b.inside _ h _ he
  refine wins lo ?_ ?_ (mem_claims.mpr ⟨_,h,rfl,m⟩)
  · rw [t.owns _ u _ z]
    exact contained g (l.valid _ u.1) (b.valid _ h) (b.inside _ h) he
  intro x hx a d
  obtain ⟨q,v',eq,w⟩ := mem_claims.mp hx
  obtain ⟨inQ,st⟩ := w.self g (b.valid q v')
  obtain ⟨inJ,atJ⟩ := span_start g (b.valid j h) he d a
  have same := (b.cover _ (b.inside _ h _ inJ)).unique ⟨v',inQ⟩ ⟨h,inJ⟩
  subst q
  exact Prod.ext (st.symm.trans atJ) eq

end Indexed

end GMP.Search.Atlas

