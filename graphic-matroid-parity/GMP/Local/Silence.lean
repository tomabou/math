import GMP.Panels.HarmonicRecover
import GMP.Panels.ReverseIsolation

/-!
# A signal with vanishing tip equations and vanishing original part

The chronological order rules out a cycle of nonzero buds.
Thus such a signal is supported on tips.
-/

namespace GMP.Local
end GMP.Local

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

theorem quiet_bud (live : h.Carrier C) (kill : h.Killed C) (zero : h.majorPart C = 0)
    (me : e ∈ t.dummy) : C e.2 = 0 := by
  obtain ⟨ps,log⟩ := h.log
  have bi := (history_core _ h.ok).bi
  by_contra ne
  refine no_dummy_cycle bi log (fun u => C u.2 ≠ 0) ?_ me ne
  intro u mu on
  have vanish : ∑ x, Pf.contact t u.1 x * C x = 0 := kill _ mu
  have next : ∃ x, x ≠ u.2 ∧ Pf.contact t u.1 x * C x ≠ 0 := by
    by_contra no
    push Not at no
    rw [sum_eq_single_of_mem u.2 (mem_univ _) (fun x _ diff => no x diff),
      show Pf.contact t u.1 u.2 = 1 from Pf.bit_one (h.walls.own _ mu),one_mul] at vanish
    exact on vanish
  obtain ⟨x,diff,hit⟩ := next
  obtain ⟨edge,nz⟩ := mul_ne_zero_iff.mp hit
  have adj : Adj t.A u.1 x := of_not_not (fun off => edge (Physical.zero off))
  rcases live _ nz with m|⟨v,mv,rfl|rfl⟩
  · have eq := congrFun zero x
    rw [majorPart,ite_eq_left m] at eq
    exact (nz eq).elim
  · exact (h.walls.separate _ mu _ mv adj).elim
  exact ⟨v,mv,nz,diff,adj⟩

theorem quiet_sum (live : h.Carrier C) (kill : h.Killed C) (zero : h.majorPart C = 0)
    (right : h.Killed E) : ∑ x, C x * face t E x = 0 := by
  apply sum_eq_zero
  intro x _
  by_cases off : C x = 0
  · exact mul_eq_zero_of_left off _
  rcases live x off with m|⟨v,mv,rfl|rfl⟩
  · have eq := congrFun zero x
    rw [majorPart,ite_eq_left m] at eq
    exact mul_eq_zero_of_left eq _
  · exact mul_eq_zero_of_right _ (right _ mv)
  exact mul_eq_zero_of_left (h.quiet_bud live kill zero mv) _

end GMP.Panels.FrozenChart
