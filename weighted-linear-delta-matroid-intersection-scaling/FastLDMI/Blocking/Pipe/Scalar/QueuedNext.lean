import FastLDMI.Blocking.Pipe.Scalar.Registrations

/-! After the common test, all unsuccessful columns move exactly one list to the left. The retained lists stay disjoint. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}


namespace Pointer
variable {A : Table n K} {loc : Fin n → Bool}
    {jobs : Finset (Fin n)} {p p' : CursorMap n} {q q' : Bins n}
    {width : ℕ} {xs ys : List (Fin n)}

structure Moved (jobs : Finset (Fin n)) (p : CursorMap n) (k : ℕ) (ys : List (Fin n)) : Prop where
  simple : ys.Nodup
  origin : ∀ i ∈ ys, i ∈ jobs ∧ p i = k+1

theorem Queued.disjoint (h : Queued jobs p q (k+1)) (g : Moved jobs p k ys) (e : 0 < k) :
    List.Disjoint ys (q k) := by
  intro i a b
  have := (g.origin _ a).2
  have := (h.exact k e (by omega) i |>.mp b).2
  omega

theorem Queued.next (h : Queued jobs p q (k+1)) (g : Moved jobs p k ys) :
    Queued jobs (retire k ys p).value (registerAt q k ys).value k := by
  constructor
  · intro a ha t
    simp only [registerAt,Function.update_apply,concat_value]
    split
    next e =>
      subst a
      exact List.nodup_append.mpr ⟨g.simple,h.simple _ ha (by omega),fun a u b v e => h.disjoint g ha u (e.symm ▸ v)⟩
    exact h.simple _ ha (by omega)
  intro a ha t i
  simp only [retire_value,registerAt,Function.update_apply,concat_value]
  by_cases u : i ∈ ys
  · obtain ⟨x,y⟩ := g.origin i u
    split
    next e =>
      simp [u,x,e]
    next e =>
      rw [h.exact _ ha (by omega),y]
      omega
  rw [if_neg u]
  split
  next e => subst a;simpa only [List.mem_append,u,false_or] using h.exact _ ha (by omega) i
  exact h.exact _ ha (by omega) i

def failed (w : ℕ) (A : Table n K) (loc : Fin n → Bool) (q : Bins n) (k : ℕ) :=
  (q (k+1)).filter (fun i => !tests loc A (rows n w k).value i)

theorem failed_iff (s : 0 < width) (h : Queued jobs p q (k+1)) (i : Fin n) :
    i ∈ failed width A loc q k ↔
      (i ∈ jobs ∧ p i = k+1) ∧ ¬hit width A loc k i := by
  rw [failed,List.mem_filter,h.exact _ (by omega) le_rfl]
  simp [←test_iff s]

theorem Queued.moved (h : Queued jobs p q (k+1)) :
    Moved jobs p k (failed width A loc q k) := by
  refine ⟨(h.simple _ (by omega) le_rfl).filter _,?_⟩
  exact fun i e => (h.exact _ (by omega) le_rfl _).mp (List.mem_filter.mp e).1

end Pointer

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
