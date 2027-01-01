import LDMI.Linear
import Mathlib.Data.Finset.Card

/-! Shortest return walks give regular principal sets, even when only
the cycle through one specified vertex has to be minimal. No symmetry
of the auxiliary exchange matrix is used. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset
variable {I K : Type} [DecidableEq I] [Field K] {A : I → I → K}
  {D : Finset I} {a b t : I} {l q : List I}

inductive Walk (A : I → I → K) (D : Finset I) (t : I) : I → List I → Prop where
  | stop : t ∈ D → Walk A D t t []
  | add {a b l} : a ∈ D → A a b ≠ 0 → Walk A D t b l → Walk A D t a (b::l)

namespace Walk
omit [DecidableEq I] in
theorem join {c : I} (w : Walk A D b a l) (z : Walk A D c b q) :
    Walk A D c a (l++q) := by
  induction w with
  | stop => exact z
  | add h e _ ih => exact .add h e ih

omit [DecidableEq I] in
theorem start (w : Walk A D t a l) : a ∈ D := by cases w <;> assumption

omit [DecidableEq I] in
theorem finish (w : Walk A D t a l) : t ∈ D := by
  induction w with
  | stop h => exact h
  | add _ _ _ ih => exact ih

omit [DecidableEq I] in
theorem mono {E : Finset I} (w : Walk A D t a l) (h : D ⊆ E) :
    Walk A E t a l := by
  induction w with
  | stop k => exact .stop (h k)
  | add k e _ ih => exact .add (h k) e ih

theorem inside (w : Walk A D t a l) : l.toFinset ⊆ D := by
  induction w with
  | stop => simp
  | add _ _ h ih => simpa using (insert_subset h.start ih)

omit [DecidableEq I] in
theorem last (w : Walk A D t a l) : t = a ∨ t ∈ l := by
  induction w with
  | stop => exact .inl rfl
  | add _ _ _ ih => exact .inr (List.mem_cons.mpr ih)

omit [DecidableEq I] in
theorem endpoint (w : Walk A D t a (b::l)) : t ∈ b::l := by
  cases w with
  | add _ _ h => exact List.mem_cons.mpr h.last

omit [DecidableEq I] in
theorem suffix (w : Walk A D t a l) (m : b ∈ l) :
    ∃ q, Walk A D t b q ∧ q.length < l.length := by
  induction w with
  | stop => simp at m
  | @add _ c r _ _ h ih =>
    rcases List.mem_cons.mp m with k | k
    · subst c
      exact ⟨_,h,by simp⟩
    obtain ⟨q,v,e⟩ := ih k
    exact ⟨_,v,by simp; omega⟩

omit [DecidableEq I] in
theorem move (w : Walk A D t a l) {i : I} (m : i ∈ a::l) (ne : i ≠ t) :
    ∃ j ∈ l, A i j ≠ 0 := by
  induction w with
  | stop => simp [ne] at m
  | @add _ c r _ e _ ih =>
    rcases List.mem_cons.mp m with k|k
    · subst i;exact ⟨c,by simp,e⟩
    obtain ⟨j,n,h⟩ := ih k
    exact ⟨j,List.mem_cons_of_mem _ n,h⟩

/-- A shortest positive walk has no forward shortcut. -/
inductive Direct (A : I → I → K) : I → List I → Prop where
  | nil {a} : Direct A a []
  | step {a b l} : A a b ≠ 0 → (∀ c ∈ l, A a c = 0) →
      Direct A b l → Direct A a (b::l)

omit [DecidableEq I] in
theorem direct (w : Walk A D t a l)
    (h : ∀ q, Walk A D t a q → q ≠ [] → l.length ≤ q.length) :
    Direct A a l := by
  induction w with
  | stop => exact .nil
  | @add a b l ha hab w ih =>
    refine .step hab ?_ (ih ?_)
    · intro c m
      by_contra e
      obtain ⟨q,hq,r⟩ := w.suffix m
      have := h _ (.add ha e hq) (by simp)
      simp only [List.length_cons] at this
      omega
    intro q hq _
    exact Nat.le_of_succ_le_succ (h _ (.add ha hab hq) (by simp))

end Walk
end FastLDMI.Blocking.Route
