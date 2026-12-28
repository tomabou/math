import GMP.Compact.Count

/-!
# One fixed body for all admissible trial counts

A successful external test permits all masks of the reduced graph.
The numerical cutoff used for comparison in the proof is absent from
the program. The last stage compares the pair count with itself.
-/

namespace GMP.Adaptive

open Execution Shortcut

def last : Check :=
  .bind Screen.pairs <| .branch (.idx .le (.snd .arg) (.snd .arg))
    Enumerate.search (.output Enumerate.initial (Enumerate.answer false))

def allTests := stages [last]

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

private theorem same_check (x : GMP.Input) (k : ℕ) (h : (Screen.pairs.eval x).1 = k) :
    last.eval x = (Enumerate.front k).eval x := by
  rw [last,Enumerate.front,Code.eval,Code.eval]
  simp only [join,Code.eval,choose,ScalarTerm.eval,Screen.number,ReadView.run,h]

private theorem retain (f : Check) (ok : Admissible f) (fs gs : List Check)
    (eq : probe fs (GMP.encode G) = probe gs (GMP.encode G)) :
    probe (f::fs) (GMP.encode G) = probe (f::gs) (GMP.encode G) := by
  obtain ⟨_,all⟩ := ok
  obtain ⟨_,_,_,out,_⟩ := all n m G
  simp only [probe,out,eq]

theorem tests_eq :
    probe allTests (GMP.encode G) = probe (tests m) (GMP.encode G) := by
  have size : (Screen.pairs.eval (GMP.encode G)).1 = m :=
    congrArg Prod.fst (Reduction.ArrayCode.numPairs_encode G)
  apply retain G _ size_ok
  apply retain G _ (span_ok false)
  apply retain G _ (span_ok true)
  simp only [probe,same_check _ _ size]

theorem program_eq (p : GraphicCode) :
    (compile allTests p).eval (GMP.encode G) = (compile (tests m) p).eval (GMP.encode G) := by
  rw [execution,execution,tests_eq]

end GMP.Adaptive
