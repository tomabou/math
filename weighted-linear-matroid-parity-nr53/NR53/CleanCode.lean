import NR53.RouteCost

/-! The proof term connecting the sweep of the raw arrays to the
mathematical phase uses the actual representative map computed from
the retained axes. It is valid also when there is no equality block. -/
set_option autoImplicit false
namespace NR53
open Finset Matrix CrossInverse Phase

namespace Prices
variable {n r e : ℕ} {S : Selection r} {l : Fin n → Fin r}
  {ρ : Fin e → Fin e} {D : Prices r e}

theorem pull_respects (labels : Labels S l) (a : (D.reindex l).Respects univ ρ) :
    D.Respects S ρ := by
  refine ⟨a.stays,?_⟩
  intro i hi x hx y hy
  obtain ⟨j,rfl⟩ := (labels.range _).mp hx
  obtain ⟨k,rfl⟩ := (labels.range _).mp hy
  simpa only [Locations.sep,reindex_mem] using a.cuts i hi j (mem_univ _) k (mem_univ _)

theorem pull_simple (labels : Labels S l) (a : (D.reindex l).Simple univ) :
    D.Simple S := by
  intro i hi j hj eq
  apply a _ hi _ hj
  intro x _ y _
  simpa only [Locations.sep,reindex_mem] using eq _ (labels.member x) _ (labels.member y)

end Prices

namespace Bundle
variable {F : Type} [Field F] [DecidableEq F] (x : Bundle F)
  {f : Fin (x.r+x.k) → Fin (x.r+x.h)} {g : Fin x.k → Fin x.h}

def rho := route x.collect.m x.collect.2.2

theorem rerouted (a : ∀ i, (f i).val = x.headIds.2 i.val)
    (b : ∀ j, (g j).val = x.tailIds.2 j.val) :
    x.sweep.d = (x.d.fold x.rho).reindex (glue f g) := by
  change readTree x.collect.m (reroute x.collect.m x.collect.2.2) = _
  rw [reroute_spec]
  change x.collect.d.fold x.rho = _
  rw [x.tree_spec a b]
  rfl

theorem check (q : Sweep x.a x.d x.inverse f g)
    (a : ∀ i, (f i).val = x.headIds.2 i.val)
    (b : ∀ j, (g j).val = x.tailIds.2 j.val) :
    x.d.Respects (retained x.inverse) x.rho ∧
    (x.d.fold x.rho).Simple (retained x.inverse) := by
  have r : x.collect.d.Respects univ x.rho := respects _ _
  have t : (x.collect.d.fold x.rho).Simple univ := simple _ _
  rw [x.tree_spec a b] at r t
  exact ⟨Prices.pull_respects q.all r,Prices.pull_simple q.all t⟩

theorem sweep_spec {L : Mat F x.r x.p} {w : Fin x.p → ℤ} {J : Selection x.p}
    (h : Sheet L w J x.a x.d) :
    x.k ≤ x.h ∧ Compact L w J x.sweep.a x.sweep.d := by
  obtain ⟨f,g,q,a,b⟩ := x.labels h.neat (h.neat.located h.weak)
  obtain ⟨r,t⟩ := x.check q a b
  have eq : x.k + (used x.inverse).card = x.h := q.size
  refine ⟨by omega,?_⟩
  change Compact L w J x.collect.a x.sweep.d
  rw [x.matrix_spec q a b,x.rerouted a b]
  exact q.update h r t

end Bundle
end NR53
