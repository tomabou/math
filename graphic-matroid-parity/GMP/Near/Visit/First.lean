import GMP.Near.Visit.Host

/-!
# Coverage by the first-coordinate lists

Use a deepest retained host containing both the target point and
some path mark. If the target is in a retained child then that child
must contain no marks. A point visits the same host because the
shared cell is wholly contained in the host.
-/

namespace GMP.Near.Visit

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route GMP.Near.Fixed

def Scanned (x : Frame) (t : Book) (b : ℕ) (p : Host) :=
  Active x t b p.1 ∧ Place x t.1 p

def Pick (x : Frame) (t : Book) (b : ℕ) (p : Host) :=
  Scanned x t b p ∧ Allowed x t.2.1 b (cell x p)

def Match (x : Frame) (t : Book) (b : ℕ) (p : Host) (i : ℕ) :=
  Scanned x t b p ∧ zone x (cell x p) i

variable {x : Frame} {R K b u v i j k l : ℕ} {t s : Book} {p : Host}

theorem Index.start (q : Index x R b t) (h : Route.Ready x R K) :
    Active x t b (vertex b t (b*b)) :=
  ⟨q.event h le_rfl,0,q.positive,(full_iff h).mpr (q.root h (q.ranks _ q.positive))⟩

theorem Index.deepest_active (q : Index x R b t) (h : Route.Ready x R K) (hi : Valid x.N i) :
    ∃ u, Active x t b u ∧ ownsAt x.s x.a u i ∧
      ∀ v, Active x t b v → ownsAt x.s x.a v i → x.dep v ≤ x.dep u := by
  classical
  let S := (Finset.range x.a.size).filter fun u => Active x t b u ∧ ownsAt x.s x.a u i
  have ne : S.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (q.start h).1.1.bound,q.start h,q.root h hi⟩⟩
  obtain ⟨u,hu,best⟩ := Finset.exists_max_image S x.dep ne
  obtain ⟨_,a,own⟩ := Finset.mem_filter.mp hu
  exact ⟨u,a,own,fun v w hit =>
    best v (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr w.1.1.bound,w,hit⟩)⟩

theorem Index.pick (q : Index x R b t) (h : Route.Ready x R K) (hi : Valid x.N i) :
    ∃ p, Pick x t b p ∧ zone x (cell x p) i := by
  obtain ⟨u,a,own,deep⟩ := q.deepest_active h hi
  by_cases leaf : x.id u ≤ x.N
  · exact ⟨(u,0),⟨⟨a,a.1.whole⟩,.inl (.inr ⟨rfl,leaf⟩)⟩,(full_iff h).mpr own⟩
  have big := lt_of_not_ge leaf
  obtain ⟨d,left|right⟩ := (h.tree.split a.1.1 big).mp own
  · refine ⟨(u,d.toNat+1),⟨⟨a,a.1.term big d⟩,?_⟩,?_⟩
    · rw [Visit.terminal]
      exact .inl (.inl rfl)
    rw [Visit.terminal]
    exact (term_iff ..).mpr left
  have step := a.1.child h (h.tree.reg.positive (right.live h.tree.reg))
  refine ⟨(u,d.toNat+3),⟨⟨a,a.1.down h d right⟩,.inr ?_⟩,?_⟩
  · rw [Visit.child]
    intro touched
    have lt := (h.tree.chain a.1.1 step.1.1 step.2).1
    exact lt.not_ge (deep _ ⟨step.1,touched⟩ right)
  rw [Visit.child]
  exact (full_iff h).mpr right

theorem Index.match_point (q : Index x R b s) (h : Route.Ready x R K)
    (r : t.1 = s.1) (pt : atRank s.2.1 0 = i)
    (a : Pick x t b p) (yes : zone x (cell x p) i) : Match x s b p i := by
  have loc := a.1.2
  rw [r] at loc
  refine ⟨⟨⟨loc.1,0,q.positive,?_⟩,loc⟩,yes⟩
  rw [pt]
  exact (full_iff h).mpr (cell_inside h p loc.2.2.1 yes)

theorem Index.meet (q : Index x R b t) (m : Index x R b s) (h : Route.Ready x R K)
    (r : t.1 = s.1) (pt : atRank s.2.1 0 = i) :
    ∃ p, Pick x t b p ∧ Match x s b p i := by
  have valid := pt ▸ m.ranks _ m.positive
  obtain ⟨p,a,yes⟩ := q.pick h valid
  exact ⟨p,a,m.match_point h r pt a yes⟩

end GMP.Near.Visit
