import FastLDMI.Window.Restricted

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K F : Type} [Fintype V] [DecidableEq V] [Field K] [Field F]
  {D : Data V K} {M : Model D} {s : State V K} {P : Finset V}
  {i j : V} {φ : K →+* F} {u v : V → F}

namespace Settled
variable (a : Settled M s P)
include a

theorem detects_all {r : V → K} {d : Finset V}
    (e : d ⊆ P) (t : Complete (duplicate D.hub D.B D.c r) d) : s.detects r := by
  apply a.detects
  refine ⟨d,t.congr ?_⟩
  rintro (x|(x|x)) u (y|(y|y)) v <;>
    simp only [mem_first,mem_second] at * <;>
    simp_all only [duplicate,pointer,Sum.elim_inl,Sum.elim_inr,limited]
  all_goals first | rw [if_pos (e ‹x ∈ d›),if_pos (e ‹y ∈ d›)] |
    rw [if_pos (e ‹x ∈ d›)] | rw [if_pos (e ‹y ∈ d›)]

end Settled

end
end FastLDMI.Gliding
