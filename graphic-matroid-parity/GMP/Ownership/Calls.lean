import GMP.Ownership.Wrappers

/-!
# A suspended computation pays for its continuation

Every observed log comes either from a successful exit or from a run
that includes the continuation on one compressed input. This dichotomy
does not require the continuation to solve the optimization problem.
-/

namespace GMP.Execution.Ownership.Wrappers

/-- On a miss the call occurs as a contiguous block of events. -/
theorem resume_events (p : GraphicCode) (z : Log Compact.Result) :
    let r := Compact.resume Compact.back p z
    z = (.inl r.1,r.2) ∨
      ∃ (u : GMP.Input) (pre post : List Event), r.2 = pre ++ ((p.eval u).2 ++ post) := by
  rcases z with ⟨bits | ⟨ids,y⟩,es⟩
  · exact .inl rfl
  exact .inr ⟨y,es,.assign :: (Compact.back ids (p.eval y).1).2,rfl⟩

private theorem includes_call (p : GraphicCode) (z : Log Compact.Result) :
    let r := Compact.resume Compact.back p z
    z = (.inl r.1,r.2) ∨ ∃ u, (p.eval u).2.length ≤ r.2.length := by
  rcases resume_events p z with hit | ⟨y,pre,post,eq⟩
  · exact .inl hit
  refine .inr ⟨y,?_⟩
  rw [eq,List.length_append,List.length_append]
  omega

theorem compact_call (L : ℕ) (p : GraphicCode) {n m : ℕ}
    (H : Instance (Fin n) (Fin m)) :
    let r := (Compact.algorithm L p).eval (GMP.encode H)
    Compact.probe L (GMP.encode H) = (.inl r.1,r.2) ∨
      ∃ u, (p.eval u).2.length ≤ r.2.length := by
  rw [Compact.execution]
  exact includes_call p _

theorem adaptive_call (L : ℕ) (p : GraphicCode) {n m : ℕ}
    (H : Instance (Fin n) (Fin m)) :
    let r := (Adaptive.algorithm L p).eval (GMP.encode H)
    Adaptive.probe L (GMP.encode H) = (.inl r.1,r.2) ∨
      ∃ u, (p.eval u).2.length ≤ r.2.length := by
  rw [Adaptive.execution]
  exact includes_call p _

end GMP.Execution.Ownership.Wrappers

