import FastLDMI.Window.NewEdge

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {a b : Option V} {m n : ℕ} {f : V → K} {c : K}
  {d : V → ℕ} {P : Finset V} {r : ℕ → ℕ} {q : Option V → ℕ}


/-!
# Updating a maximum in the physical table

Only the contacts in the specified prefix have to agree with the
permanent columns. This matters for groups whose internal tight edges
are removed from the new table.
-/

def oldTests (s : State V K) (D : Data V K) (i : V) (a : Option V) := s.row D a i

def applicable (s : State V K) (D E : Data V K) (q : Option V → ℕ) (m : ℕ)
    (P : Finset V) :=
  ∀ i ∈ P, ∀ a, Present q m a →
    Trace.row E i a = permanent s D (D.c i) (D.B i) a

theorem provisional_tests (s : State V K) (D : Data V K) :
    oldTests s D = fun y => provisional s (D.c y) (D.B y) := by
  ext i a
  cases a with
  | none => rfl
  | some j =>
    change D.B i ⬝ᵥ s.vector j = _
    rw [State.vector_dot]; rfl

theorem compatible {E : Data V K} {u v : Option (V × Option V)}
    (h : s.Closed M) (w : Reorder s r q) (p : Function.Injective d)
    (e : applicable s D E q (r n) P)
    (x : Gold s.rank n (oldTests s D) P d u)
    (y : Best d q (Extras s q (r n) (Trace.row E) P) v) :
    Gold q (r n) (Trace.row E) P d (preferred d (r ∘ s.rank) q u v) := by
  let X := fun i => permanent s D (D.c i) (D.B i)
  have f : inZone q (r n) (Trace.row E) P = inZone q (r n) X P := by
    ext i
    by_cases a : i.1 ∈ P
    · by_cases k : Present q (r n) i.2
      · simp only [inZone,Touch,e i.1 a i.2 k,X]
      simp [inZone,Touch,k]
    simp [inZone,a]
  have g : Extras s q (r n) (Trace.row E) P = Extras s q (r n) X P := by
    ext; simp only [Extras,f]
  rw [g] at y
  rw [provisional_tests] at x
  rw [gold_iff,f,← gold_iff]
  exact w.restore h p x y

end
end FastLDMI.Gliding
