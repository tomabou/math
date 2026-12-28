import GMP.Simplified.Rate
import GMP.Shortcut.Prices

/-!
# The cost of a simplification followed by a scalar solver

Use the length of the *scalar* log of the inner program even for
subroutines operating on records. All arrays in the wrapper itself
have one scalar per cell. This file separates its affine contribution
from the unique call, if any, on the reduced input.
-/

namespace GMP.Compact

open Execution Reduction.ArrayCode

abbrev Body := GMP.Input → Cost.Run (Array Bool)

def inside (f : Body) : Reduction.ArrayCode.Solver :=
  fun x => Cost.bind (f x) importBits

def outer (f : Body) : Body :=
  fun x => Cost.bind (wrap (inside f) x) exportBits

variable {n m : ℕ} (G : Instance (Fin n) (Fin m)) (f : Body)

def term :=
  if G.retained.card = 0 then 0 else (f (Reduction.ArrayCode.encode G.pack.reduced)).2

private theorem load (ok : Correct G (f (Reduction.ArrayCode.encode G))) :
    Reduction.ArrayCode.Solves G (inside f (Reduction.ArrayCode.encode G)).1 ∧
      (inside f (Reduction.ArrayCode.encode G)).2 ≤ (f (Reduction.ArrayCode.encode G)).2 + 6+9*m := by
  obtain ⟨r,c⟩ := import_spec ok.1
  exact ⟨⟨_,r,ok.2⟩,by rw [inside,Cost.bind_cost]; omega⟩

theorem measured (ok : 0 < G.retained.card →
    Correct G.pack.reduced (f (Reduction.ArrayCode.encode G.pack.reduced))) :
    Correct G (outer f (Reduction.ArrayCode.encode G)) ∧
    (outer f (Reduction.ArrayCode.encode G)).2 ≤ 131+65*n+636*m+term G f := by
  have a := fun h => load G.pack.reduced f (ok h)
  have b : subcost G (inside f) ≤ term G f+6+9*m := by
    rw [subcost,term]
    by_cases empty : G.retained.card = 0
    · rw [ite_eq_left empty,ite_eq_left empty]; omega
    rw [ite_eq_right empty,ite_eq_right empty]
    exact (a (Nat.pos_of_ne_zero empty)).2.trans (by have := G.retained_le; omega)
  obtain ⟨solved,time⟩ := wrap_spec G (inside f) (fun h => (a h).1)
  obtain ⟨best,lift⟩ := exportSolver_spec G (z := wrap (inside f) (Reduction.ArrayCode.encode G)) solved
  exact ⟨best,lift.trans (by omega)⟩

end GMP.Compact
