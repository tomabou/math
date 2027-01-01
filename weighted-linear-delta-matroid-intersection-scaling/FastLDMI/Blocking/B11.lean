import FastLDMI.Blocking.B10

/-! B11 transports every disjoint extension through a successful pivot.
Conversely, feasibility in the reduced tower guarantees disjointness. -/

namespace FastLDMI.Blocking.Root
open LDMI Sum Finset

variable {K X Y : Type} [Field K] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {A : X → Y → K} {S : Finset X} {T : Finset Y} {p : Y}

theorem Square.column (h : Square A S T) (hp : p ∈ T) : ∃ u ∈ S, A u p ≠ 0 := by
  obtain ⟨i,hi,nz⟩ := Reg.row h (rect_alt A) (show inr p ∈ _ from by simpa)
  cases i with
  | inr => exact (nz rfl).elim
  | inl u => exact ⟨u,by simpa using hi,by simpa [Edge,rect] using nz⟩

namespace Shape

variable {n : ℕ} {s : Shape n} {x : s.Slice} {w : Web K s}
  {u : Duo n} {a : s.Path} {b : Board K s} {z : Move s}

theorem sep_pair {T : Finset (Fin n)} :
    Disjoint (pairSet u) T ↔ u.1 ∉ T ∧ u.2 ∉ T := by simp [pairSet]

theorem Route.separate (h : s.Route K w u a) (g : s.Fits K (s.strip K w u a) x) :
    s.Separate (s.take u a) x := by
  induction s with
  | base n =>
    apply (sep_pair (T := (base n).top x)).mpr
    constructor
    · intro e; simpa [strip,without] using g u.1 e
    · intro e; simpa [strip,without] using g u.2 e
  | step s n ih =>
    refine ⟨ih h.1 g.1,sep_pair.mpr ⟨?_,?_⟩⟩
    · intro e
      obtain ⟨j,_,nz⟩ := g.2.column e
      exact nz (reduce_p h.2 j)
    · intro e
      obtain ⟨j,_,nz⟩ := g.2.column e
      exact nz (reduce_q h.2 j)

theorem Route.extension (h : s.Route K w u a) (sep : s.Separate (s.take u a) x) :
    s.Fits K w (s.join (s.take u a) x) ↔ s.Fits K (s.strip K w u a) x := by
  induction s with
  | base n =>
    obtain ⟨he,hf⟩ := sep_pair.mp (by simpa only [top_take] using sep.last)
    rw [Fits,top_join,top_take,Fits,strip]
    constructor
    · intro g i hi
      have e : i ≠ u.1 := by rintro rfl; exact he hi
      have f : i ≠ u.2 := by rintro rfl; exact hf hi
      simp [without,e,f,g i (mem_union_right _ hi)]
    · intro g i hi
      rcases mem_union.mp hi with ep|inX
      · simp only [pairSet,mem_insert,mem_singleton] at ep
        rcases ep with rfl|rfl
        · exact h.1
        · exact h.2.1
      · have r := g i inX
        simp [without] at r
        exact r.1.1
  | @step m s n ih =>
    have sy := sep.1.last
    rw [take,top_take] at sy
    obtain ⟨he,hf⟩ := sep_pair.mp sy
    obtain ⟨hp,hq⟩ := sep_pair.mp sep.2
    rw [Fits,Fits,join,take,strip]
    simp only [top_join,top_take,pairSet,insert_union,singleton_union]
    exact and_congr (ih h.1 sep.1) (square_reduce h.2 he hf hp hq)

theorem Can.extend (sk : Skew b.2) (h : s.Can K b z)
    (sep : s.Separate (s.take z.1 z.2) x) :
    s.Feasible K b (s.join (s.take z.1 z.2) x) ↔ s.Feasible K (s.play K b z) x := by
  obtain ⟨he,hf⟩ := sep_pair.mp (by simpa only [top_take] using sep.last)
  rw [Feasible,top_join,top_take,pairSet,insert_union,singleton_union,Feasible,play]
  exact and_congr (h.1.extension sep) (centre_reduce sk h.2 he hf)

end Shape
end FastLDMI.Blocking.Root
