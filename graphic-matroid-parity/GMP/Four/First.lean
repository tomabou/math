import GMP.Four.Scene

/-!
# First distinctions

Both the level and the color of a first distinction are measured
before any color is excluded.
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

theorem Free.le (a : m.Free i x) (e : d ≤ i) : m.Free d x :=
  ⟨fun _ h => a.unused _ (h.trans_le e),fun _ h => a.missed _ (h.trans_le e)⟩

theorem Same.symm (a : m.Same i b u v) : m.Same i b v u :=
  fun _ e l => (a _ e l).symm

theorem Same.trans (a : m.Same i b u v) (e : m.Same i b v w) : m.Same i b u w :=
  fun _ h t => (a _ h t).trans (e _ h t)

theorem Same.le (a : m.Same i b u v) (e : d ≤ i) : m.Same d b u v :=
  fun _ h t => a _ (h.trans_le e) t

theorem Same.monotone (a : m.Same i none u v) : m.Same i b u v :=
  fun _ h _ => a _ h (allows _)

theorem Quiet.same (a : m.Quiet Q i) (hu : Q u) (hv : Q v) : m.Same i b u v := by
  intro A e _
  by_contra bad
  exact a A e ⟨u,hu,v,hv,bad⟩

theorem Quiet.le (a : m.Quiet Q i) (e : d ≤ i) : m.Quiet Q d :=
  fun A h => a A (h.trans_le e)

theorem first_of_apart (a : ¬ m.parts i none x z) : ∃ d < i, m.First d x z := by
  classical
  have h : ∃ d, Has (m.delta d x z) := by
    by_contra! no
    apply a
    intro A _ _
    by_contra p
    exact no _ ⟨A,rfl,p⟩
  let d := Nat.find h
  have first : m.parts d none x z := by
    intro A lt _
    by_contra p
    exact Nat.find_min h lt ⟨A,rfl,p⟩
  have lt : d < i := lt_of_not_ge (fun e => a (Same.le first e))
  exact ⟨d,lt,first,Nat.find_spec h⟩

theorem First.unique (a : m.First d x z) (e : m.First i x z) : d = i := by
  obtain ⟨A,fa,h⟩ := a.apart
  obtain ⟨B,fb,g⟩ := e.apart
  rcases lt_trichotomy d i with l|l|l
  · exact (h (e.prior A (fa.trans_lt l) (allows _))).elim
  · exact l
  · exact (g (a.prior B (fb.trans_lt l) (allows _))).elim

theorem First.mono (a : m.First d x z) (hi : d < i)
    (e : m.parts i (some c) x z) : m.cuts.name d (m.delta d x z) = c := by
  apply m.cuts.mono a.apart
  intro A ha
  by_contra ne
  exact ha.2 (e A (ha.1.trans_lt hi) (allowed ne))

theorem First.visible (a : m.First d x z) (hi : d < i)
    (h : allow b (m.cuts.name d (m.delta d x z))) : ¬ m.parts i b x z := by
  obtain ⟨A,n,ok⟩ := some_visible m.cuts d a.apart h
  exact fun e => n.2 (e _ (n.1.trans_lt hi) ok)

theorem Early.active (a : m.Early y d p) : Has (m.group d y) := by
  obtain ⟨A,f,h⟩ := a.chosen
  exact ⟨A,f,h.1⟩

theorem Early.unique (a : m.Early y d p) (q : m.Early y i p') : d = i := by
  obtain ⟨A,fa,h⟩ := a.active
  obtain ⟨B,fb,g⟩ := q.active
  rcases lt_trichotomy d i with l|l|l
  · exact (q.prior A (fa.trans_lt l) h).elim
  · exact l
  · exact (a.prior B (fb.trans_lt l) g).elim

end Scene
end GMP.Four
