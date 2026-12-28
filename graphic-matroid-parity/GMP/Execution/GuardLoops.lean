import GMP.Execution.Domains

/-!
# Composing guarded computations

The extra operations are paid by the operation which requires
a guard. Adding a test before a defaulting scalar computation
costs at most four additional events, including reading and
binding the array length. The same factor of five works at all
nesting depths. There is no factor per iteration or composition.
-/

namespace GMP.Execution.Domain

variable {X Y : Type}

/-- The result is unchanged. The second log includes the new tests. -/
def Within (p q : Log X) : Prop :=
  q.1 = p.1 ∧ q.2.length ≤ 5 * p.2.length

theorem Within.refl (p : Log X) : Within p p := ⟨rfl,by omega⟩

theorem Within.map {p q : Log X} (h : Within p q) (f : X → Y) :
    Within (post p f) (post q f) := ⟨congrArg f h.1,h.2⟩

theorem Within.join {p q : Log X} {u v : X → Log Y} (h : Within p q)
    (k : ∀ y, Within (u y) (v y)) :
    Within (Execution.join p u) (Execution.join q v) := by
  rcases h with ⟨a,b⟩
  simp only [Within,Execution.join,a,List.length_append,List.length_cons]
  exact ⟨(k _).1,by have := (k p.1).2; omega⟩

theorem Within.choose {p q : Log Bool} {u v s t : Unit → Log X}
    (h : Within p q) (yes : Within (u ()) (s ())) (no : Within (v ()) (t ())) :
    Within (Execution.choose p u v) (Execution.choose q s t) := by
  rcases h with ⟨a,b⟩
  unfold Execution.choose
  rw [a]
  split
  · simp only [Within,List.length_append,List.length_cons]
    exact ⟨yes.1,by have := yes.2; omega⟩
  simp only [Within,List.length_append,List.length_cons]
  exact ⟨no.1,by have := no.2; omega⟩

theorem repeat_spec {p q : ℕ × X → Log X} {ok : ℕ × X → Prop}
    (body : ∀ u, ok u ∧ Within (p u) (q u)) (n i : ℕ) (x : X) :
    rounds q ok n i x ∧ Within (repeatFrom p n i x) (repeatFrom q n i x) := by
  induction n generalizing i x with
  | zero =>
    simp only [rounds,repeatFrom]
    exact ⟨trivial,Within.refl _⟩
  | succ n ih =>
    obtain ⟨good,same,cost⟩ := body (i,x)
    obtain ⟨safe,res,price⟩ := ih (i+1) (p (i,x)).1
    simp only [rounds,repeatFrom,same,Within,List.length_cons,List.length_append]
    exact ⟨⟨good,safe⟩,res,by omega⟩

theorem stop_spec {p q : ℕ × X → Log (X × Bool)} {ok : ℕ × X → Prop}
    (body : ∀ u, ok u ∧ Within (p u) (q u)) (n i : ℕ) (x : X) :
    early q ok n i x ∧ Within (stopFrom p n i x) (stopFrom q n i x) := by
  induction n generalizing i x with
  | zero =>
    simp only [early,stopFrom]
    exact ⟨trivial,Within.refl _⟩
  | succ n ih =>
    obtain ⟨good,same,cost⟩ := body (i,x)
    simp only [early,stopFrom,same]
    by_cases flag : (p (i,x)).1.2 = true
    · simp only [flag,↓reduceIte,Within,List.length_append,List.length_cons]
      exact ⟨⟨good,trivial⟩,trivial,by omega⟩
    obtain ⟨safe,res,price⟩ := ih (i+1) (p (i,x)).1.1
    simp only [flag,Bool.false_eq_true,↓reduceIte,Within,List.length_append,List.length_cons]
    exact ⟨⟨good,safe⟩,res,by omega⟩

end GMP.Execution.Domain

