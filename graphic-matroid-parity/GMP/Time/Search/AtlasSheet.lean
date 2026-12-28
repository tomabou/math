import GMP.Time.Search.AtlasHalves
import GMP.Time.Search.AtlasExact

/-!
# The selector propagated through an aligned binary union
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry
attribute [local irreducible] dot signature Geometry.encode climb reveal margin outline wash paint punctured gap

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

/-- Selector equations for a power-of-two side union. Every equation
is a union of memberships in earlier gates of the same table. -/
def emits (s : Store) (p : Tree) (f : ℕ) (b : Bit) : ℕ → ℕ → ℕ → Prop
  | 0,i,z => ∃ j, Off p i 0 j ∧ regionAt s p j f ∧
      value (dot 5 (tag ((s,p.shape j),f)).1
        (slice (((s,p.shape j),block p i 0),z)).1) = b
  | d+1,i,z =>
      emits s p f b d i (bisect (((s,block p i d),block p i (d+1)),z)).1 ∨
      emits s p f b d (p.path i d)
        (bisect (((s,block p (p.path i d) d),block p i (d+1)),z)).1

variable {d f z : ℕ} {a : Ink} {b : Bit}

theorem Outside.sub {R A : Region} (h : Outside s a R)
    (u : ∀ e, A e → R e) : Outside s a A :=
  fun e q x => h e q (u e x)

namespace Tiling

variable (l : Tiling s K H p)
include l

theorem bounded (n : p.node i) : Bounded K (p.shape i) := (l.valid i n).bounded

theorem small (n : p.node i) (q : 2^d < p.depth i) : Small K (block p i d) :=
  ⟨l.bounded (l.proper.ancestor n.2 q),l.bounded n⟩

variable (L : Layout s N K H) (g : Incidence s N)
include L g

theorem first (n : p.node i) (q : 2^0 < p.depth i)
    (valid : validInk N a) (h : Outside s a (difference s (block p i 0)))
    (ok : Beam s N (block p i 0) a z) (r : f ≤ N) (v : Off p i 0 j)
    (x : regionAt s p j f) :
    value (dot 5 (tag ((s,p.shape j),f)).1
      (slice (((s,p.shape j),block p i 0),z)).1) = wash s a f :=
  (slice_exact L g (l.bounded v.node) valid h
    (fun _ _ => l.off_down n q v) ok).evaluate r x

theorem emits_iff (n : p.node i) (q : 2^d < p.depth i) (valid : validInk N a)
    (h : Outside s a (difference s (block p i d)))
    (ok : Beam s N (block p i d) a z) (r : f ≤ N) :
    emits s p f b d i z ↔ difference s (block p i d) f ∧ wash s a f = b := by
  induction d generalizing i z with
  | zero =>
    rw [emits,l.gap_off n q]
    constructor
    · rintro ⟨j,v,x,t⟩
      exact ⟨⟨_,v,x⟩,(l.first L g n q valid h ok r v x).symm.trans t⟩
    rintro ⟨⟨j,v,x⟩,t⟩
    exact ⟨_,v,x,(l.first L g n q valid h ok r v x).trans t⟩
  | succ d ih =>
    have low : ∀ e, difference s (block p i d) e → difference s (block p i (d+1)) e :=
      fun _ x => (l.halves_gap n q).mpr (.inl x)
    have high : ∀ e, difference s (block p (p.path i d) d) e →
        difference s (block p i (d+1)) e :=
      fun _ x => (l.halves_gap n q).mpr (.inr x)
    have y := l.halves n q
    have u := ih n (double_step q) (h.sub low)
      (bisect_exact L g (l.small n (double_step q)) valid h (fun e _ => low e) ok)
    have v := ih y.1 y.2 (h.sub high)
      (bisect_exact L g (l.small y.1 y.2) valid h (fun e _ => high e) ok)
    rw [emits,u,v,l.halves_gap n q,or_and_right]

end Tiling

end GMP.Search.Atlas

