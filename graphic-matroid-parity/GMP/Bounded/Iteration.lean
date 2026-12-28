import GMP.Bounded.Control

/-!
# Preserving both forms of loop

The annotated trace is never an argument of the next iteration.
The counter, state and exit flag agree at every visit.
-/

namespace GMP.Execution.Bounded.Sim

open Physical (Run only)

variable {X : Type}

theorem repeat_rule {r : ℕ × X → Run X} {g : ℕ × X → Log X}
    (h : ∀ x, Sim (r x) (g x)) (n i : ℕ) (x : X) :
    Sim (Physical.repeatFrom r n i x) (repeatFrom g n i x) := by
  induction n generalizing i x with
  | zero => exact same _
  | succ n ih =>
    obtain ⟨e,a,p⟩ := h (i,x)
    obtain ⟨f,b,q⟩ := ih (i+1) (g (i,x)).1
    rw [Physical.repeatFrom,repeatFrom]
    refine ⟨.guard :: (e ++ .arithmetic :: f),?_,.cons _ (p.append (q.cons _))⟩
    funext z
    simp [a,only,b]

theorem stop_rule {r : ℕ × X → Run (X × Bool)} {g : ℕ × X → Log (X × Bool)}
    (h : ∀ x, Sim (r x) (g x)) (n i : ℕ) (x : X) :
    Sim (Physical.stopFrom r n i x) (stopFrom g n i x) := by
  induction n generalizing i x with
  | zero => exact same _
  | succ n ih =>
    obtain ⟨e,a,p⟩ := h (i,x)
    rw [Physical.stopFrom,stopFrom]
    by_cases stop : (g (i,x)).1.2 = true
    · simp only [stop,ite_true]
      refine ⟨.guard :: (e ++ [.guard]),?_,.cons _ (p.append (.same _))⟩
      funext z
      simp [a,only,stop]
    · obtain ⟨f,b,q⟩ := ih (i+1) (g (i,x)).1.1
      simp only [stop]
      refine ⟨.guard :: (e ++ .guard :: .arithmetic :: f),?_,
        .cons _ (p.append (.cons _ (q.cons _)))⟩
      funext z
      simp [a,only,stop,b]

end GMP.Execution.Bounded.Sim
