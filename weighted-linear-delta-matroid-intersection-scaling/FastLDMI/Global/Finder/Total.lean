import FastLDMI.Global.Finder.Local

/-! # The full physical panel gives a saturated local one-source problem -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]

namespace Slots
variable {r f : V → K} {B : Matrix V V K}

/-- With no cuts the current basis contains every position and the
orthogonal complement of the response span is exactly the source line. -/
structure Total (s : Slots V) (B : Matrix V V K) (f : V → K) : Prop extends s.Pure B where
  all : s.usable = univ
  source : f ≠ 0
  spans : ∀ r : V → K, (∀ d, s.Allowed d → ¬s.Success B f d r) → ∃ c : K, r = c • f

theorem Total.detect {s : Slots V} (z : s.Total B f) (m : ¬ ∃ c : K, r = c • f) :
    ∃ d, s.Allowed d ∧ s.Success B f d r := by
  by_contra! a
  exact m (z.spans _ a)

theorem shift {s : Slots V} {d : Finset V}
    (b : s.Success B f d r) (c : K) : s.Success B f d (r+c • f) := by
  let t := Star.pointer s.hub
  change KernelTest (s.pair B) (d.disjSum d) (f ∘ t) (r ∘ t + c • (f ∘ t))
  intro z a l v x y g
  rw [add_dotProduct,smul_dotProduct,x,smul_zero,add_zero] at y
  obtain ⟨n,z,l⟩ := b z (a+l*c) l v x y (by
    intro j h
    rw [g j h]
    change (a • (f ∘ t) + l • (r ∘ t + c • (f ∘ t))) j =
      ((a+l*c) • (f ∘ t) + l • (r ∘ t)) j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)
  refine ⟨n,?_,l⟩
  simpa [l] using z

end Slots

end
end FastLDMI.Global.Finder
