import FastLDMI.TS2.Glue.Advance

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Glue

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

variable {s : Slots U}

def Weight (s : Slots U) (d : Finset U) : ℕ := ∑ i ∈ d, s.height i

theorem home (p : Frame X x e s) (t : Span C e) {d : Finset U} (u : s.Allowed d)
    {i j : U} (a : i ∈ d) (b : j ∈ d) (h : x.m (e i) = x.m (e j)) : i = j :=
  inl.inj (u.2 (show inl i ∈ d.disjSum d by simpa using a) (show inl j ∈ d.disjSum d by simpa using b)
    (show s.hub i = s.hub j from t.inj (by rw [p.hub,p.hub,h])))

theorem fork (p : Frame X x e s) (t : Span C e) (o : Open P C x L X)
    {d : Finset U} (z : s.Allowed d) :
    (↑d : Set U).PairwiseDisjoint (fun i => (X.read e).pick i) := by
  intro i a j b n
  apply disjoint_left.mpr
  intro k v w
  have h : x.m (e i) = x.m (e k) := by
    by_contra g
    exact (o.blocks (t.mem i) g).1 ((mem_filter.mp v).2)
  have h' : x.m (e j) = x.m (e k) := by
    by_contra g
    exact (o.blocks (t.mem j) g).1 ((mem_filter.mp w).2)
  exact n (home p t z a b (h.trans h'.symm))

theorem low (o : Open P C x L X) (a : Surface P C x L) (t : Span C e) (i : U) :
    X.height (e i) ≤ ((X.read e).pick i).card := by
  have u := (o _ (t.mem i)).cheap (a.span t i) ⟨i,rfl⟩ (mem_univ _)
  exact u.trans <| card_le_card_of_injOn Subtype.val
    (fun _ m => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩)
    (fun _ _ _ _ g => Subtype.ext g)

theorem account (p : Frame X x e s) (t : Span C e) (o : Open P C x L X)
    (a : Surface P C x L) {d : Finset U} (z : s.Allowed d) :
    Weight s d ≤ (d.biUnion (X.read e).pick).card := by
  rw [Weight,card_biUnion (fork p t o z)]
  rw [p.height]
  exact sum_le_sum fun i _ => low o a t i

end Glue

end
end FastLDMI.TS2
