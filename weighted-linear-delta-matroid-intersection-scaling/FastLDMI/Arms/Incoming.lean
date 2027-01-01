import FastLDMI.Arms.Process

/-! # Formal nonvanishing along any reachable path -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Portal

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t : Finset V} {f g : V → K}
    {X A : Site V K} {L M P : List (Site V K)} {x y v : V → K}

theorem hit.response (a : hit h B s f g) (k : Clean h B s) :
    ∃ t, Packet h s t ∧ g ⬝ᵥ echo B t f ≠ 0 := by
  obtain ⟨t,m,w,z⟩ := a
  have c : Packet h s t := ⟨m,w,nonempty_of_test z⟩
  exact ⟨_,c,((c.broken k).signal _ _).mp z⟩

theorem March.incoming (q : March h B A.zone P t)
    (k : Clean h B A.zone) (a : A.Active h B) (n : t.Nonempty)
    (m : ((start A.normal f).process h B P).F v = 0) :
    A.normal ⬝ᵥ v = 0 ∧ ∀ H ∈ P, B H.pivot ⬝ᵥ v = 0 := by
  induction P using List.reverseRecOn generalizing t v with
  | nil => exact ⟨m,by simp⟩
  | append_singleton L X ih =>
    obtain ⟨_,l,r⟩ := q.split
    obtain ⟨_,u,rfl,c,j⟩ := r.step
    obtain rfl := j.last
    rw [process_snoc] at m
    have y : X.zone ⊆ A.zone := subset_union_left.trans l.sub
    have s := k.restrict y u.whole
    have nn : (X.zone ∪ _).Nonempty := n.mono subset_union_right
    obtain ⟨b,d⟩ := advance_F_zero.mp m
    obtain ⟨g₁,g₂⟩ := ih l nn b
    refine ⟨g₁,?_⟩
    intro H p
    rcases List.mem_append.mp p with z|z
    · exact g₂ _ z
    rw [List.mem_singleton.mp z]
    by_contra w
    have blocked (t) (e : Packet h X.zone t) := ih l nn ((d t e).resolve_right w)
    have proper : X.zone ⊂ A.zone := by
      obtain ⟨i,n⟩ := n
      exact ⟨y,fun p => disjoint_left.mp c.disjoint.symm n (p (l.sub (mem_union_right _ n)))⟩
    rcases l.awake c u k a proper with z|⟨Y,o,z⟩
    · obtain ⟨t,e,h⟩ := (u.power _ z).response s
      exact h (blocked t e).1
    obtain ⟨t,e,h⟩ := (u.power _ z).response s
    exact h ((blocked t e).2 _ o)

theorem March.incoming_hit (q : March h B A.zone P s)
    (k : Clean h B A.zone) (a : A.Active h B) (u : t ⊆ s) (r : Clean h B t)
    (m : hit h B t g A.normal ∨ ∃ H ∈ P, hit h B t g (B H.pivot))
    (f : V → K) :
    ∃ t', Packet h t t' ∧ ((start A.normal f).process h B P).F (echo B t' g) ≠ 0 := by
  rcases m with z|⟨H,p,z⟩
  · obtain ⟨t',e,h⟩ := z.response r
    exact ⟨_,e,fun w => h (q.incoming k a (e.nonempty.mono (e.sub.trans u)) w).1⟩
  obtain ⟨t',e,h⟩ := z.response r
  exact ⟨_,e,fun w => h ((q.incoming k a (e.nonempty.mono (e.sub.trans u)) w).2 _ p)⟩

end FastLDMI.Arms
