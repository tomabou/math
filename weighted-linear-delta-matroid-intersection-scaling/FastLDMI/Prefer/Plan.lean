import FastLDMI.Prefer.Loop
import FastLDMI.Fold.Completion
import FastLDMI.Response.Action

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Prefer
open Polar Arbor Unroll Replay MM MM.Schur TimeSplit Response
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n k : ℕ} {P Q : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {e : V ≃ Fin n} {R : Matrix (Fin k) V K} {w : Path P D s}
  {o : Adapt.Output K k n} {t : ℕ}
def hubs (s : Fin k → Event V K) (e : V ≃ Fin n) := fun i => e (s i).hub

structure Plan (Q : Input V K) (w : Path P D s) (e : V ≃ Fin n) (R : Matrix (Fin k) V K)
    (o : Adapt.Output K k n) : Prop where
  swap : Switch P Q D
  answers : Answers w R
  done : Adapt.GoodAt true (send e R (first w)⁻¹) (limits e s) (lengths s) (initial w e) o

  preferred : ∀ i : Fin k,
    Pivots (Adapt.prices o.step (Response.initial w e) i.val)
      (Adapt.travel o.step (send e R (first w)⁻¹ i) i.val) (hubs s e i) →
    (o.step i).hub = hubs s e i

namespace Plan
variable (a : Plan Q w e R o)
include a

theorem price (i : Fin k) :
    prices w e o (i.val+1) = pay (s i) (acts e o i) (prices w e o i) := by
  have h := a.done.row i i.isLt
  ext j
  rw [prices,Adapt.prices,Adapt.trace_step,Function.comp_apply,Adapt.Stage.pay_apply,h.zone,h.length]
  simp only [limits_at,Equiv.symm_apply_apply,lengths,pay,grow,prices,acts,
    Function.comp_apply,Equiv.eq_symm_apply]

theorem travel (i : Fin k) (u : t ≤ k) :
    Adapt.travel o.step (send e R (first w)⁻¹ i) t ∘ e = R i ᵥ* (basis w e o t)⁻¹ := by
  induction t with
  | zero => exact send_at ..
  | succ t ih =>
    let j : Fin k := ⟨t,u⟩
    rw [Adapt.travel,Adapt.trace_step _ _ _ j,← (a.done.valid j j.isLt).applies,
      transported,← inv_submatrix_equiv,fan_cast,step w e o j,Matrix.mul_inv_rev,
      ← vecMul_vecMul,← ih (Nat.le_of_succ_le u)]

theorem pivot (i : Fin k) :
    Pivots (prices w e o i) (R i ᵥ* (basis w e o i)⁻¹) (acts e o i).hub := by
  rw [← a.travel i i.isLt.le]
  have m := a.done.pivots i
  simp only [prices,acts,Pivots,Function.comp_apply,Equiv.apply_symm_apply]
  exact ⟨m.1,fun j => m.2 _⟩

theorem row (i : Fin k) :
    (acts e o i).row = trimFan (prices w e o i) (acts e o i).hub (s i).len
      (divided (acts e o i).hub (R i ᵥ* (basis w e o i)⁻¹)) := by
  have h := a.done.row i i.isLt
  rw [← a.travel i i.isLt.le]
  ext j
  simp only [acts,h.valid.2.1,h.extract,Adapt.selected_divided]
  simp only [lengths,trimFan,divided,prices,
    Function.comp_apply,Equiv.eq_symm_apply,Equiv.apply_symm_apply,Pi.smul_apply]

theorem tie (i : Fin k) (m :
    Pivots (prices w e o i) (R i ᵥ* (basis w e o i)⁻¹) (s i).hub) :
    (acts e o i).hub = (s i).hub := by
  rw [← a.travel i i.isLt.le] at m
  rw [acts]
  apply (Equiv.symm_apply_eq e).mpr
  apply a.preferred
  refine ⟨m.1,?_⟩
  intro j
  obtain ⟨j,rfl⟩ := e.surjective j
  exact m.2 j

end Plan

end
end FastLDMI.Prefer
