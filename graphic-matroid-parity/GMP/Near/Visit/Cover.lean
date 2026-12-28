import GMP.Near.Visit.Select

/-!
# Coverage by the second-coordinate list
-/

namespace GMP.Near.Visit

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route GMP.Near.Digits

variable {x : Frame} {R K b u v i j k l : ℕ} {t : Book} {p : Code} {d : Bool}

theorem Index.band (q : Index x R b t) (h : Route.Ready x R K)
    (fit : x.H ≤ x.D^36) (hj : j ≤ b*b) (hk : k ≤ b*b)
    (a : Above x.s x.a (x.down (vertex b t j) d) (vertex b t k))
    (hit : Strip x (x.down (vertex b t j) d) (vertex b t k) i)
    (no : ∀ l < b, ¬Strip x (x.down (vertex b t j) d) (vertex b t k) (atRank t.2.1 l)) :
    Picked x t b i := by
  have live := hit.1.live h.tree.reg
  have v := q.event h hk
  obtain ⟨l,hl,s,ne,yes⟩ := slot_cover h fit v.1 live a hit
  obtain ⟨good,eq,inside⟩ := slot_sound h fit v.1 live a hl s ne
  refine band_picked hj hk d hl s rfl ⟨good,eq.trans (a.1.trans v.2),.inr ?_⟩ yes
  rintro ⟨m,hm,own⟩
  exact no m hm (inside _ own)

theorem Index.child (q : Index x R b t) (h : Route.Ready x R K)
    (fit : x.H ≤ x.D^36) (hj : j ≤ b*b)
    (hit : ownsAt x.s x.a (x.down (vertex b t j) d) i)
    (maximal : ∀ k ≤ b*b, ownsAt x.s x.a (vertex b t k) i →
       x.dep (vertex b t k) ≤ x.dep (vertex b t j)) :
    Picked x t b i := by
  have here := q.event h hj
  have step := here.child h (h.tree.reg.positive (hit.live h.tree.reg))
  by_cases has : Touched x t.2.1 b (full (x.down (vertex b t j) d))
  · obtain ⟨k,hk,a,target,no⟩ := q.strip h here hit step.2 maximal has
    exact q.band h fit hj hk a target no
  apply wing_picked hj d (show 2 < 3 by decide) rfl
  · exact ⟨.full step.1.1,step.1.2,.inr has⟩
  exact (full_iff h).mpr hit

theorem Index.cover (q : Index x R b t) (h : Route.Ready x R K)
    (fit : x.H ≤ x.D^36) (hi : Valid x.N i) : Picked x t b i := by
  obtain ⟨j,hj,own,maximal⟩ := q.deepest h hi
  have here := q.event h hj
  by_cases leaf : x.id (vertex b t j) ≤ x.N
  · apply wing_picked hj false (show 0 < 3 by decide) rfl
    · exact ⟨.full here.1,here.2,.inl (.inr ⟨rfl,leaf⟩)⟩
    exact (full_iff h).mpr own
  have big := lt_of_not_ge leaf
  obtain ⟨d,term|child⟩ := (h.tree.split here.1 big).mp own
  · apply wing_picked hj d (show 1 < 3 by decide) rfl
    · exact ⟨.term here.1 big,here.2,.inl (.inl rfl)⟩
    exact (term_iff ..).mpr term
  exact q.child h fit hj child maximal

end GMP.Near.Visit
