import FastLDMI.Execution.Control.Agreement

/-! Safety composes on the actual arguments passed by the numerical interpreter. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}

namespace Safe

variable {f g : A → B} {h : A → C} {p : Prog f} {x : A}

theorem widen {a : ℕ} (u : Safe b p x) (w : b ≤ a) : Safe a p x :=
  fun i hi j hj => (u i hi j hj).trans w

theorem cast (u : Safe b p x) (e : ∀ y, f y = g y) : Safe b (p.cast e) x := by
  obtain rfl := funext e
  exact u

theorem pair {q : Prog h} (u : Safe b p x) (v : Safe b q x) :
    Safe b (p.pair q) x :=
  within_join.mpr ⟨within_join.mpr ⟨u,v⟩,bare _ _⟩

theorem seq {g : B → C} {q : Prog g} (u : Safe b p x) (v : Safe b q (f x)) :
    Safe b (p.seq q) x := by
  rw [← (prog_exact p x).1] at v
  exact within_join.mpr ⟨within_join.mpr ⟨u,bare _ _⟩,v⟩

theorem bind {g : A × B → C} {q : Prog g} (u : Safe b p x) (v : Safe b q (x,f x)) :
    Safe b (p.bind q) x := by
  rw [← (prog_exact p x).1] at v
  exact within_join.mpr ⟨within_join.mpr ⟨u,bare _ _⟩,v⟩

theorem branch {t : A → Prop} [DecidablePred t] {r : Prog (fun y => decide (t y))}
    {q : Prog g} (w : Safe b r x) (u : t x → Safe b p x) (v : ¬t x → Safe b q x) :
    Safe b (Prog.branch r p q) x := by
  apply Safe.cast
  simp only [Safe,sheet,within_join,(number_exact r.code x).1,decide_eq_true_eq]
  refine ⟨⟨w,bare _ _⟩,?_⟩
  split
  · exact u ‹_›
  · exact v ‹_›

theorem forward {g : (A × Fin m) × B → B} {q : Prog g} {ok : B → Prop}
    (size : m ≤ b) (u : Safe b p x) (start : ok (f x))
    (body : ∀ (y : B) (i : Fin m), ok y →
      Safe b q ((x,i),y) ∧ ok (g ((x,i),y))) :
    Safe b (Prog.forward m p q) x := by
  have a : ok (runNumber p.code x).value := by rw [(number_exact p.code x).1];exact start
  apply within_join.mpr
  refine ⟨u,within_loop (ok:=ok) size a ?_⟩
  intro y i hy
  rw [(number_exact q.code ((x,i),y)).1]
  exact body y i hy

end Safe

end FastLDMI.Steps.Arithmetic
