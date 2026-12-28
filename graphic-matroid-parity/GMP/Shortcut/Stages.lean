import GMP.Shortcut.Verify
import GMP.Screen.Dispatch
import GMP.SpanCheck.Front

/-!
# The two inexpensive stopping criteria

The initial scan retains its original position and trace. If its
size test fails, we try spanning in decreasing and increasing order.
Each test starts from the unchanged array of original endpoints.
-/

namespace GMP.Shortcut

open GMP.Execution

theorem size_ok : Admissible Screen.front := by
  refine ⟨1,?_⟩
  intro n m G
  obtain ⟨J,hf,eq,price⟩ := Screen.front_spec G
  exact ⟨J,_,Screen.optimum G hf,eq,by simpa only [one_mul] using price⟩

theorem span_ok (up : Bool) : Admissible (SpanCheck.front up) := by
  refine ⟨2,?_⟩
  intro n m G
  obtain ⟨J,_,⟨b,_,yes,res⟩,time⟩ := SpanCheck.front_spec up G
  exact ⟨J,b,yes,res,time⟩

def stages (more : List Check) : List Check :=
  Screen.front :: SpanCheck.front false :: SpanCheck.front true :: more

theorem stages_ok {more : List Check} (h : ∀ f ∈ more, Admissible f) :
    ∀ f ∈ stages more, Admissible f := by
  intro f mem
  simp only [stages,List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | rest
  · exact size_ok
  · exact span_ok false
  · exact span_ok true
  exact h f rest

private theorem initial (f : Check) (fs : List Check) (x : GMP.Input) (z : Log Answer) :
    Screen.observe (f.eval x) = some z → probe (f :: fs) x = (.inl z.1,z.2) := by
  rw [probe]
  generalize f.eval x = a
  rcases a with ⟨⟨⟨g,m⟩,b⟩,es⟩
  cases b
  · intro h
    cases h
  intro h
  have eq : (m,es ++ [.assign,.guard]) = z := Option.some.inj h
  subst z
  rfl

/-- A hit at the original size test still determines every event. -/
theorem first {x : GMP.Input} {z : Log Answer} (h : Screen.probe x = some z)
    (more : List Check) : probe (stages more) x = (.inl z.1,z.2) := by
  exact initial Screen.front (SpanCheck.front false :: SpanCheck.front true :: more) x z h

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

/-- If either scan spans, an answer is obtained without any later test.
The first success takes priority. -/
theorem spanning (up : Bool) (h : ((SpanCheck.front up).eval (GMP.encode G)).1.2 = true)
    {more : List Check} (ok : ∀ f ∈ more, Admissible f) :
    ∃ a, (probe (stages more) (GMP.encode G)).1 = .inl a := by
  refine succeeds G (stages_ok ok) ?_ h
  cases up
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

end GMP.Shortcut
