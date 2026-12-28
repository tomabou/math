import GMP.Shortcut.Stages
import GMP.Enumerate.Front
import GMP.Screen.Verify
import GMP.Shortcut.Readout
import GMP.SpanCheck.Witness

/-!
# A fixed continuation and an executable branch on all small inputs

Choose L before seeing a graph. At most 2^L trial masks will be
examined, and only after all earlier tests have failed. Successful
measurements include every earlier attempt. When m > L the algorithm
continues with the general solver if both spanning tests failed.
-/

namespace GMP.Shortcut

open GMP.Execution

def tests (L : ℕ) : List Check := stages [Enumerate.front L]

theorem enumeration_ok (L : ℕ) : Admissible (Enumerate.front L) := by
  refine ⟨Enumerate.factor L,?_⟩
  intro n m G
  obtain ⟨J,good,output,price⟩ := Enumerate.front_spec L G
  exact ⟨J,decide (m ≤ L),good,output,price⟩

theorem tests_ok (L : ℕ) : ∀ f ∈ tests L, Admissible f := by
  apply stages_ok
  intro f mem
  obtain rfl := List.mem_singleton.mp mem
  exact enumeration_ok L

theorem all_sizes (L : ℕ) (h : ScalarTarget) : Guaranteed (tests L) :=
  guarantee (tests_ok L) h

theorem certificate {n m : ℕ} (G : Instance (Fin n) (Fin m)) (fs : List Check)
    (checks : ∀ f ∈ fs, Admissible f) {f : Check} (member : f ∈ fs)
    (accepts : (f.eval (GMP.encode G)).1.2 = true) :
    ∃ z : Log Answer, probe fs (GMP.encode G) = (.inl z.1,z.2) ∧
      z.1.size = m ∧ G.Maximum (GMP.decode m z.1) ∧
      ∀ p : GraphicCode, (compile fs p).Executes (GMP.encode G) z := by
  obtain ⟨a,ok⟩ := succeeds G checks member accepts
  have good := result G checks
  rw [ok] at good
  have e : probe fs (GMP.encode G) =
      (.inl a,(probe fs (GMP.encode G)).2) := Prod.ext ok rfl
  exact ⟨(a,(probe fs (GMP.encode G)).2),e,good.1,good.2,hit e⟩

theorem small (L : ℕ) {n m : ℕ} (G : Instance (Fin n) (Fin m)) (h : m ≤ L) :
    ∃ z : Log Answer, probe (tests L) (GMP.encode G) = (.inl z.1,z.2) ∧
      z.1.size = m ∧ G.Maximum (GMP.decode m z.1) ∧
      ∀ p : GraphicCode, (compile (tests L) p).Executes (GMP.encode G) z := by
  obtain ⟨_,_,output,_⟩ := Enumerate.front_spec L G
  have accepts : ((Enumerate.front L).eval (GMP.encode G)).1.2 = true :=
    (congrArg Prod.snd output).trans (decide_eq_true h)
  have member : Enumerate.front L ∈ tests L :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact certificate G (tests L) (tests_ok L) member accepts

end GMP.Shortcut
