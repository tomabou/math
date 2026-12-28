import GMP.Near.Bins.Query

/-!
# Discarding the numerical state

Dropping the outer directory and union cache forfeits only their
remaining credit. The inner cursors and the invalidation mask are
still available in the next state.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit

variable {E : Type}

def retain (v : Active E) : Memory E :=
  let a := v.2.1.1.2
  (((a.1.1.1.1,a.1.1.2),a.1.2),a.2)

def release (v : Active E) : Run (Graph × Memory E) := ret (v.1,retain v)

theorem checkedRelease : Checked Bit (release (E := E)) := by
  have m : Move Bit (fun z : Active E => (z.1,retain z)) := by
    unfold retain
    certify_cost
  exact .value m

variable {N : Network} {x : Epoch} {R : Rule x} {S : Snapshot E} {A B : ℕ} {v : Active E}

theorem Online.retained (h : Online N R S A B v) :
    Primed (file x.1) S x.2 (retain v) := by
  have eq := h.epoch
  subst x
  obtain ⟨graph,d,r,f,made,ready⟩ := h
  have mask := ready.1.1.2.1.2.1
  exact ⟨rfl,made.ok.1,ready.1.1.2.1.2.2,⟨mask.1,fun i hi => (mask.2 i hi).mp⟩,
    d,made.inner,ready.1.1.2.2⟩

theorem release_spec (h : Online N R S A B v) (C : ℕ) :
    let z := release v
    z.1.1 = N.g ∧ z.1.2.1.2 = payload v ∧
    Primed (file x.1) S x.2 z.1.2 ∧
      z.2+memoryBank S A z.1.2 ≤ balance S A B C v := by
  refine ⟨h.1,rfl,h.retained,?_⟩
  simp only [release,ret,retain,memoryBank,balance,backendBank]
  omega

end GMP.Near.Bins
