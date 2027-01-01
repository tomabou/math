import FastLDMI.Stability.Depth

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle Arbor
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h i j : V} {q : V → ℤ} {L M : Matrix V V K}
  {c : V → Bool} {τ : Twig V K} {x : Bed V K} {a : V → Twig V K} {l t : ℤ}
  {e : U → V} {k : U} {f : V → K}

omit [Fintype V] [DecidableEq U] in
theorem alt_name (s : Span C e) (b : Branch P C h q L l f x M) (r : Names (x.m ∘ e)) :
    ∃ j : Names (x.m ∘ e), j ≠ r := by
  obtain ⟨i,ci,n⟩ := b.split
  obtain ⟨j,rfl⟩ := s.fill i ci
  obtain ⟨k,z⟩ := s.fill h b.center
  rw [← z] at n
  by_cases y : name (x.m ∘ e) j = r
  · exact ⟨name (x.m ∘ e) k,fun d => n (congrArg Subtype.val (y.trans d.symm))⟩
  exact ⟨_,y⟩

omit [Fintype V] [Field K] [DecidableEq U] in
theorem child_hit (s : Span C e) (p : 0 < l) (w : l < t)
    (z : Reaches C c (.fork l f x a) t) :
    ∃ r : Names (x.m ∘ e), Reaches (region C x.m r.val) c (a r.val) (t-l) := by
  obtain ⟨i,j,⟨u,v,d⟩,m⟩ := z
  rw [depth] at m
  split at m
  · rename_i k
    obtain ⟨i,rfl⟩ := s.fill i u
    exact ⟨name (x.m ∘ e) i,e i,j,⟨⟨u,rfl⟩,⟨v,k.symm⟩,d⟩,
      show depth (e i) j (a (x.m (e i))) = t-l from by omega⟩
  omega

omit [Fintype V] in
theorem constant_child (m : Closed P c) (u : Small C c (.fork l f x a) l)
    (b : Branch P C h q L l f x M)
    (ch : ∀ i, C i → Arbor.Real P (region C x.m (x.m i)) (x.m i) x.q M (a (x.m i)))
    (i : V) (p : C i) : c i = c (x.m i) := by
  by_contra n
  have d : Sep (region C x.m (x.m i)) c i (x.m i) :=
    ⟨⟨p,rfl⟩,⟨b.low.internal p,b.low.fixed _ p⟩,n⟩
  have h₀ := depth_positive (ch _ p) m d
  have h₁ := smaller b.positive u (x.m i) _ _ d
  omega

omit [Fintype V] [Field K] [DecidableEq U] in
theorem bicolored (s : Span C e) (z : ∃ i j, Sep C c i j)
    (w : ∀ i, C i → c i = c (x.m i)) :
    ∃ r t : Names (x.m ∘ e), c r.val = true ∧ c t.val = false := by
  obtain ⟨i,j,ci,cj,d⟩ := z
  obtain ⟨r,rfl⟩ := s.fill i ci
  obtain ⟨t,rfl⟩ := s.fill j cj
  rw [w _ ci,w _ cj] at d
  have n : c (name (x.m ∘ e) r).val ≠ c (name (x.m ∘ e) t).val := d
  cases g : c (name (x.m ∘ e) r).val <;> cases h : c (name (x.m ∘ e) t).val
  · exact (n (g.trans h.symm)).elim
  · exact ⟨_,_,h,g⟩
  · exact ⟨_,_,g,h⟩
  exact (n (g.trans h.symm)).elim

end
end FastLDMI.Stability
