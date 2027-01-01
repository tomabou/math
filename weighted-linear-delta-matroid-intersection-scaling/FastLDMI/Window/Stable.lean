import FastLDMI.Window.Clock

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {M : Model D}
  {i j k : V} {a b : Option V} {m n : ℕ} {f : V → K} {c : K}
  {d : V → ℕ} {P : Finset V} {r : ℕ → ℕ} {q : Option V → ℕ}

variable [DecidableEq K] (h : s.Closed M) (b₀ : ∀ i, d i < m)

theorem offset_eq (p : 0 < n) {a : ℕ} (b : a < m) :
    ∀ k, dilate m n + a + 1 ≠ dilate m k := by
  intro k e
  by_cases q : n < k
  · exact (dilate_gap p q _ b).ne e
  have z := (dilate_mono m).monotone (le_of_not_gt q)
  omega

include h

theorem later (t : 0 < s.stamp i) (d : V → ℕ) (m : ℕ) :
    dilate m (s.born i) < schedule s d m (some i) := by
  classical
  rw [schedule]
  split
  · omega
  exact dilate_mono m (h.valid.before t)

include b₀

theorem unique_time (inj : Function.Injective d) (p : s.known a) (t : s.known b)
    (e : schedule s d m a = schedule s d m b) : a = b := by
  classical
  have y (i : V) (u : extra s (some i)) : 0 < s.born i :=
    h.valid.prev (h.valid.eligible (inserted h u).2.1).active
  have l (i : V) (u : extra s (some i)) (a : Option V) (z : ¬ extra s a) :
      schedule s d m (some i) ≠ schedule s d m a := by
    rw [(schedule_ok h b₀).normal _ z]
    simp only [schedule,u,if_true]
    exact offset_eq (y _ u) (b₀ i) _
  by_cases x : extra s a
  · cases a with
    | none => cases x
    | some i =>
      by_cases w : extra s b
      · cases b with
        | none => cases w
        | some j =>
          simp only [schedule,x,w,if_true] at e
          have q : s.born i = s.born j := by
            rcases lt_trichotomy (s.born i) (s.born j) with p|p|p
            · have := dilate_gap (y _ x) p _ (b₀ i); omega
            · exact p
            · have := dilate_gap (y _ w) p _ (b₀ j); omega
          rw [q] at e
          exact congrArg some (inj (by omega))
      exact (l i x b w e).elim
  by_cases w : extra s b
  · cases b with
    | none => cases w
    | some i => exact (l i w a x e.symm).elim
  rw [(schedule_ok h b₀).normal _ x,(schedule_ok h b₀).normal _ w] at e
  exact h.valid.book.unique p t ((dilate_mono m).injective e)

end
end FastLDMI.Gliding
