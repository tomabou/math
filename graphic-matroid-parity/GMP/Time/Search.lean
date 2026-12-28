import GMP.Time.Search.AmortTotal

/-!
# The deterministic ordered graphical search

One checked set of four methods handles every compact graphic instance.
The semantic statements concern the actual arrays returned by the scalar
programs. They charge the very same executions, from the input board to
the returned hit flag, augmentation, frozen prefix, or combined result.

The local calendar uses tables built during each setup. The two
orientation queues, their incremental filters, and both ordered scans
are included in the bound. The algorithm does not receive a schedule,
a tree, a rank oracle or a table as auxiliary input.
-/

namespace GMP.Search.U1

/-- Probe, next, freeze and both, with no per-instance program parameters. -/
def methods : Schedule.Methods := Forge.methods Desk.localLibrary

/-- A single absolute coefficient for all four methods. -/
noncomputable def cost : ℝ := Schedule.Plant.coefficient (Amort.coefficient+1500000)

theorem nonneg : 0 ≤ cost := by
  unfold cost Schedule.Plant.coefficient
  positivity

theorem correct {n m : ℕ} (size : Schedule.Compact n m)
    (G : Instance (Fin n) (Fin m)) :
    Schedule.Correct methods n m G cost :=
  Forge.correct Amort.priced size G

end GMP.Search.U1

