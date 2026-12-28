import GMP.Console.Probe

/-!
# The adjacent contact law for the registered T service
-/

namespace GMP.Panels.FrozenChart.RegistryPlan

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Panels.Commit
open GMP.Trail GMP.Reduction.ArrayCode

variable {n m k c p e limit : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit}
  {a : Frozen.Archive} {h : FrozenChart G s t k a}
  {W E V : Type} {get : Shelf.Get W} {reader : E → Digit}
  {L L' : Trail.Library} {P : Tour.Points} {w₀ w' : W}
  {S : Plugs.Store} {F : Thick.Device W E} {H : Dispatch.Service V}
  (N : h.RegistryPlan true H)

attribute [local irreducible] pack

theorem thick_law (acc : Thick.Accurate F get c reader p e h L' P w')
    (lib : Valid h L) (stored : Plugs.Materialized (k,L,h.pack.1.1) S)
    (scope : Console.Focus V (Console.Desk F))
    (pay : Console.quote F n ≤ limit)
    (ready : ∀ B x, N.valid B x → B.Bounded true → ∀ u,
      (B.view true).initial.Refines u → (B.view true).virtual.Accurate u →
      ∀ v, (N.catalog B x).valid u v →
        B.Current F reader p e L' P w' (scope.split v).2) :
    N.ProbeLaw (Console.mount F scope) (h.stems L a.rows P w₀) S limit := by
  intro B x ok bound u low hit
  exact B.visibleT (w₀:=w₀) acc lib stored scope (Commit.funds (N.catalog B x) u limit) pay
    (ready B x ok bound u low hit)

end GMP.Panels.FrozenChart.RegistryPlan
