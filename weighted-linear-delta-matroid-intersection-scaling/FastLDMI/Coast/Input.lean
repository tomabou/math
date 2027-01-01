import FastLDMI.Coast.Lane

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}


namespace Lane

theorem incoming (l : Lane h q B A.zone P t)
    (c : Calm h B A.zone) (a : Bright h B A) (n : t.Nonempty)
    (m : ((start A.normal f).process q B P).F x = 0) :
    A.normal ⬝ᵥ x = 0 ∧ ∀ H ∈ P, B H.pivot ⬝ᵥ x = 0 := by
  induction P using List.reverseRecOn generalizing t x with
  | nil => exact ⟨m,by simp⟩
  | append_singleton L X ih =>
    obtain ⟨_,r,b⟩ := l.split
    obtain ⟨_,u,rfl,d,j⟩ := b.journey.step
    obtain rfl := j.last
    rw [process_snoc] at m
    have s := b.member (.head _)
    have v := (s.bright (B := B) Subset.rfl).mp u
    have k := s.clean (c.restrict (subset_union_left.trans r.sub) u.whole)
    have nn : (X.zone ∪ _).Nonempty := n.mono subset_union_right
    obtain ⟨y,e⟩ := advance_F_zero.mp m
    obtain ⟨g₁,g₂⟩ := ih r nn y
    refine ⟨g₁,?_⟩
    intro H p
    rcases List.mem_append.mp p with z|z
    · exact g₂ _ z
    rw [List.mem_singleton.mp z]
    by_contra w
    have blocked (t) (g : Packet q X.zone t) := ih r nn ((e t g).resolve_right w)
    rcases r.journey.light c a u d n with z|⟨Y,o,z⟩
    · obtain ⟨t,g,h⟩ := (v.power _ z).response k
      exact h (blocked t g).1
    obtain ⟨t,g,h⟩ := (v.power _ z).response k
    exact h ((blocked t g).2 _ o)

theorem port (l : Lane h q B A.zone P s)
    (c : Calm h B A.zone) (a : Bright h B A) (u : t ⊆ s) (w : Whole h t)
    (m : sees h B t g A.normal ∨ ∃ X ∈ P, sees h B t g (B X.pivot)) (f : V → K) :
    ∃ z ⊆ t, Shape h z ∧ z.Nonempty ∧
      ((start A.normal f).process q B P).F (echo B z g) ≠ 0 := by
  have d := c.restrict (u.trans l.sub) w
  rcases m with ⟨z,n,b,v⟩|⟨X,p,z,n,b,v⟩
  · have k := nonempty_of_test v
    exact ⟨_,n,b,k,fun r => ((d.broken n b k).signal _ _).mp v
      (l.incoming c a (k.mono (n.trans u)) r).1⟩
  have k := nonempty_of_test v
  exact ⟨_,n,b,k,fun r => ((d.broken n b k).signal _ _).mp v
    ((l.incoming c a (k.mono (n.trans u)) r).2 _ p)⟩

end Lane


end
end FastLDMI.Coast
