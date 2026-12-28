import GMP.Queries.Anchor.Setup
import GMP.Queries.Bridge.Trim

/-!
# What the surviving names remember

This is a mathematical invariant, with no extra history allocated
for it. Every requested cut was either part of the initial sort or
has been processed on the open graph. The invariant is hereditary
under arbitrary deletions.
-/

namespace GMP.Queries.Anchor

open Ordered (Table alphabet value)
open Bridge (trimmed Present)

abbrev Cuts := ℕ → ℕ → Prop

variable {A : Type} {d C L H K c q i j : ℕ} {p : Directory} {t : Table}
  {x : Multiset (Entry A d)} {E : Bridge.Config} {r s : Entry A d}
  {V W : Multiset (Edge A d)} {D : Cuts}

def after (p : Directory) (L H : ℕ) (V : Multiset (Edge A d)) (c q : ℕ) :=
  trimmed p.1 (low L c) (high L c) H (low L c+q) V

def Tracked (p : Directory) (L H : ℕ) (V : Multiset (Edge A d)) (c q : ℕ) :=
  low L c+q ∈ alphabet p.2 ∨ ∃ U, V ≤ after p L H U c q

theorem Tracked.restrict (a : Tracked p L H V c q) (sub : W ≤ V) :
    Tracked p L H W c q := by
  rcases a with m|⟨u,l⟩
  · exact .inl m
  · exact .inr ⟨u,sub.trans l⟩

def relabel (p : Directory) (t : Table) (L H K : ℕ) (r : Entry A d) :=
  rename t (label p L H K r)

theorem graph_iff {w : Edge A d} : w ∈ graph p t L H K x ↔
    ∃ r ∈ x, relabel p t L H K r = w := by
  rw [graph,Multiset.map_map,Multiset.mem_map]
  rfl

def vertex (p : Directory) (t : Table) (L H K : ℕ) (r : Entry A d) (b : Bool) :=
  Ordered.number t (address p L H K r b)

theorem Model.slot (b : Model E C L H K x p t) (i : ℕ)
    (hi : i < Ordered.count p.1) : (Ordered.record p.1 i).2 < E.M := by
  obtain ⟨u,m,_,_,e⟩ := b.listed.record i hi
  rw [e]
  exact b.ok.1.good u m

theorem Model.present (b : Model E C L H K x p t) (m : r ∈ x)
    (hr : relabel p t L H K r ∈ V) (z : i ∈ tokens (d+1) r.2.2) :
    ∃ j, Present p.1 V j ∧ value p.1 j = low L r.2.1.1 + i := by
  obtain ⟨j,hj,e⟩ := b.listed.covers r m i z
  refine ⟨j,⟨hj,Multiset.mem_map.mpr ⟨_,hr,?_⟩⟩,congrArg Prod.fst e⟩
  rw [e]
  rfl

theorem Model.comparison (b : Model E C L H K x p t)
    (m : r ∈ x) (n : s ∈ x) (hr : relabel p t L H K r ∈ V)
    (hs : relabel p t L H K s ∈ V) (z : i ∈ tokens (d+1) r.2.2)
    (w : j ∈ tokens (d+1) s.2.2) (same : r.2.1.1 = s.2.1.1)
    (eq : digit p L H r.2.1.1 i = digit p L H s.2.1.1 j)
    (a : Tracked p L H V r.2.1.1 q) : i < q ↔ j < q := by
  rw [← same] at eq
  rcases a with old|⟨U,sub⟩
  · exact old_cut b.listed.valid b.prev.valid old eq
  obtain ⟨u,hi,e⟩ := b.present m hr z
  obtain ⟨v,hj,g⟩ := b.present n hs w
  rw [← same] at g
  have pr := Bridge.aligned b.listed.valid sub hi hj
  rw [e,g] at pr
  have a := pr (Nat.le_add_right _ _) (ceiling ((b.ok.2 r m).2 _ z))
    (Nat.le_add_right _ _) (ceiling ((b.ok.2 s n).2 _ w))
    (agrees b.listed.valid b.prev.valid eq).1
  simpa only [Nat.add_lt_add_iff_left] using a

end GMP.Queries.Anchor
