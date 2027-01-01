import FastLDMI.TS2.Compress.Top

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Compress

open Port
open Star (unitVec target)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {B : Matrix V V K} {f y x b : V → K} {p r h i j : V}
    {t d J R : Finset V} {s : Slots V} {w : V → ℕ}

variable {β X : Matrix V V K} {u v : Record V K} {k : V} {D E : Finset V}

namespace Skeleton
variable (a : Skeleton s h R w B f β)
include a

theorem escape (v : Wing s h E) (l : p ∉ Core s h R)
    (mx : Top s h w B f J) (z : s.Success B f (insert p E) y) :
    (∃ d ⊆ Core s h R, s.Success B f d y ∧ score w (insert p E) ≤ score w d) ∨
    (s.Success B f (insert p J) y ∧ score w (insert p E) ≤ score w (insert p J)) := by
  by_cases u : ∃ d ⊆ Core s h R, s.Success B f d y ∧ score w (insert p E) ≤ score w d
  · exact Or.inl u
  right
  have n (D) (g : Wing s h D) (t : score w E ≤ score w D)
      (r) (m : r ∈ R) (h : β p r ≠ 0) : ¬s.Success B f (insert r D) y := by
    intro q
    apply u
    refine ⟨_,g.core m,q,?_⟩
    rw [v.score (off_core.mp l).1,g.score (a.fresh _ m)]
    exact Nat.add_le_add (a.cost _ l _ m h) t
  obtain ⟨o,d⟩ := (a.alone v l (n E v le_rfl)).mp z
  obtain ⟨e,wid,t⟩ := mx
  have p' := t E v o
  refine ⟨(a.alone e l (n J e p')).mpr ⟨wid,d⟩,?_⟩
  rw [v.score (off_core.mp l).1,e.score (off_core.mp l).1]
  exact Nat.add_le_add_left p' _

theorem repaired (l : p ∉ Core s h R) (mx : Top s h w B f J)
    (z : Tips B (room s h J) f R X) (y : V → K) :
    s.Success B f (insert p J) y ↔ y ⬝ᵥ cap p R (β p) X ≠ 0 := by
  obtain ⟨l',k⟩ := off_core.mp l
  rw [mx.1.split a.toValid l']
  exact z.signal_cap (a.localize mx.1 l) a.alt mx.2.1
    (fun m => l' (mx.1.room a.toValid m)) k y

end Skeleton

end Compress

end
end FastLDMI.TS2
