import GMP.Compact.Count
import GMP.Compact.Certificate
import GMP.Stable.Miss
/-!
# Counting the same execution that returns the optimum

The left side of each equality is the length of a scalar trace. The
right side is computed from the input dimensions, the selected pair
count, the attempted tests and, only on a miss, the continuation.
-/

namespace GMP.Compact

open Execution

variable {n m : ℕ} (L : ℕ) (G : Instance (Fin n) (Fin m))

/-- A successful observation needs no condition on the size of a
possible continuation. Its body need not even be supplied. -/
theorem hit_price {z : Log Shortcut.Answer}
    (yes : probe L (GMP.encode G) = (.inl z.1,z.2)) :
    z.2.length = outside G (GMP.decode m z.1).card + attempted L G := by
  rw [← attempted_eq]
  exact (certificate L G yes).2.2.2.1

/-- On a miss the same formula adds the actual continuation cost.
The size obligation for this theorem is part of Guaranteed. -/
theorem exact_price (p : GraphicCode) (size : Sized L p) {z : Log Shortcut.Answer}
    (run : (algorithm L p).Executes (GMP.encode G) z) :
    z.2.length = outside G (GMP.decode m z.1).card + (attempted L G + carried L G p) := by
  have cost := exact_outer G (innerBody L p) (fun _ => size _ _ G.pack.reduced)
  rw [callee] at cost
  have eq := erased L p (GMP.encode G)
  rw [(Code.executes_iff ..).mp run] at eq
  rw [← eq] at cost
  exact cost

/-- A uniform program with the exact charge and both asymptotic
bounds on its unique execution, expressed on the raw endpoint array. -/
def Priced : Prop :=
  ∃ p : GraphicCode, ∃ C : ℝ, 0 ≤ C ∧
    (∀ x z, (algorithm L p).Executes x z ↔ resume back p (probe L x) = z) ∧
    ∀ (v r : ℕ) (a : Array ℕ) (h : Endpoints.Valid v r a),
      let H := Endpoints.graph h
      ∃! z : Log Shortcut.Answer, (algorithm L p).Executes (v,a) z ∧
        z.1.size = r ∧ H.Maximum (GMP.decode r z.1) ∧
        z.2.length = outside H (GMP.decode r z.1).card + (attempted L H + carried L H p) ∧
        (z.2.length : ℝ) ≤ C * Simplified.rate H

theorem priced (h : Guaranteed L) : Priced L := by
  obtain ⟨p,C,pos,size,exec,ok⟩ := h
  refine ⟨p,C,pos,exec,?_⟩
  intro v r a valid H
  obtain ⟨z,⟨run,len,best,le⟩,unique⟩ := ok v r a valid
  have law := exact_price L (Endpoints.graph valid) p size (z := z)
  rw [Endpoints.roundtrip valid] at law
  refine ⟨z,⟨run,len,best,law run,le⟩,?_⟩
  intro y hy
  exact unique y ⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.2⟩

end GMP.Compact
