import FastLDMI.Coast.Direct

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


/-- A valid prefix for terminal comparisons. -/
structure Route (h q : V → V) (B : Matrix V V K) (A : Site V K)
    (P : List (Site V K)) (t : Finset V) : Prop where
  lane : Lane h q B A.zone P t
  exit : ∀ L X R, P = L ++ X :: R → Exit h q B A L X
  row : ∀ X ∈ P, X.zone.card ≤ 2 ∨ Row B A.zone X

def Open (h : V → V) (B : Matrix V V K) (s : Finset V) (P : List (Site V K)) :=
  ∀ L X R, P = L ++ X :: R →
    ∃ u, Journey h B s L (X.zone ∪ u) ∧
      Cross B X.zone u X.normal (B X.pivot) ∧ ∃ j ∈ u, B X.pivot j ≠ 0

theorem init (z : Binary q) (A : Site V K) (B : Matrix V V K) (h : V → V) :
    Route h q B A [] A.zone := by
  refine ⟨⟨.nil _,z,?_,?_⟩,?_,?_⟩ <;> simp

theorem suffix_eq (j : Journey h B s P t) (b : Journey h B s P u) : t = u := by
  induction j with
  | nil => exact b.last
  | @cons s Y v _ _ _ p q _ ih =>
    obtain ⟨_,_,f,d₁,d₂⟩ := b.step
    rw [p] at f
    have y := congrArg (fun j => j \ Y.zone) f
    simp only [union_sdiff_cancel_left q.disjoint,union_sdiff_cancel_left d₁.disjoint] at y
    exact ih (y.symm ▸ d₂)

theorem Route.extend (l : Route h q B A P s) (v : Lane h q B s N t)
    (m : Open h B s N) (c : Calm h B A.zone) (a : Bright h B A) :
    Route h q B A (P ++ N) t := by
  have g (L X R) (y : N = L ++ X :: R) :
      Exit h q B A (P ++ L) X ∧ Row B A.zone X := by
    obtain ⟨u,r,d,e⟩ := m L X R y
    have o : X ∈ N := by simp [y]
    have j : Lane h q B s L (X.zone ∪ u) := by
      obtain ⟨_,l₁,l₂⟩ := (show Lane h q B s (L ++ X :: R) t from y ▸ v).split
      have z := l₁.journey
      exact suffix_eq z r ▸ l₁
    exact ⟨Exit.direct (l.lane.join j) c a (v.member o) (v.journey.member o).1 d e,
      Coast.row d e (subset_union_right.trans (r.sub.trans l.lane.sub))⟩
  refine ⟨l.lane.join v,?_,?_⟩
  · intro L X R y
    rcases choose_block y.symm with ⟨_,n⟩|⟨_,rfl,n⟩
    · exact l.exit _ _ _ n
    exact (g _ _ _ n).1
  intro X u
  rcases List.mem_append.mp u with b|b
  · exact l.row _ b
  obtain ⟨L,R,d⟩ := List.append_of_mem b
  exact Or.inr (g L _ R d).2

theorem Route.done (l : Route h q B A P (s ∪ u)) (v : Slice q B s N)
    (m : Mirror h q s) (z : Cross B s u 0 0) (c : Calm h B A.zone) (a : Bright h B A) :
    Route h q B A (P ++ N) u := by
  refine ⟨l.lane.join (extend_empty v.march m z),?_,?_⟩
  · intro L X R y
    rcases choose_block y.symm with ⟨_,n⟩|⟨_,rfl,n⟩
    · exact l.exit _ _ _ n
    exact origin c a v m l.lane z n.symm
  intro X u
  rcases List.mem_append.mp u with b|b
  · exact l.row _ b
  exact (fromSlice v m c.fix b).imp_right fun y => y.sub (subset_union_left.trans l.lane.sub)


end
end FastLDMI.Coast

