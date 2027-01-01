import FastLDMI.Window.Across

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

open Star.Generic

theorem covers :
    a.frame.Out (vec (spare P (s.label D))) (build a.fixed a.valid.facts.prop.alt D.c).w := by
  have l := local_system a.frame a.fixed a.valid.facts.prop.alt D.c (spare P (s.label D))
  exact l.upper (a.source (incl V K)) (a.cross (incl V K))

theorem detects {r : V → K} (u : Pass (limited P D.hub) D.B D.c r) : s.detects r := by
  rw [pass_iff a.fixed a.valid.facts.prop.alt] at u
  by_contra bad
  have silent : s.Silent (incl V K) (vec r) := by
    intro i n
    change lift (incl V K) r ⬝ᵥ _ = _
    rw [lift_dot,State.vector_dot,at_zero]
    by_contra k
    exact bad ⟨i,n,k⟩
  exact u (a.kills silent a.covers)

end Settled

end
end FastLDMI.Gliding
