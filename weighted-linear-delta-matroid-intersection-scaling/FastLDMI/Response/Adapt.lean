import FastLDMI.Response.Feed

/-! # Pulling the adaptive output back to the physical axes -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Response
open Polar Arbor Unroll Replay MM MM.Schur TimeSplit
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n k : ℕ} {P Q : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {e : V ≃ Fin n} {R : Matrix (Fin k) V K} {w : Path P D s}
  {o : Adapt.Output K k n} {t : ℕ}

def acts (e : V ≃ Fin n) (o : Adapt.Output K k n) (i : Fin k) : Action V K :=
  ⟨e.symm (o.step i).hub, (o.step i).norm ∘ e⟩

def lengths (s : Fin k → Event V K) (i : Fin k) := (s i).len

def initial (w : Path P D s) (e : V ≃ Fin n) := flipPrice (w.x 0).q D ∘ e.symm

def prices (w : Path P D s) (e : V ≃ Fin n) (o : Adapt.Output K k n) (t : ℕ) :=
  Adapt.prices o.step (initial w e) t ∘ e

def basis (w : Path P D s) (e : V ≃ Fin n) (o : Adapt.Output K k n) :=
  Adapt.trace (fun g N => fan g.hub g.row * N) (acts e o) (first w)

theorem step (w : Path P D s) (e : V ≃ Fin n) (o : Adapt.Output K k n) (i : Fin k) :
    basis w e o (i.val+1) = fan (acts e o i).hub (acts e o i).row * basis w e o i :=
  Adapt.trace_step _ _ _ i

structure Plan (Q : Input V K) (w : Path P D s) (e : V ≃ Fin n) (R : Matrix (Fin k) V K)
    (o : Adapt.Output K k n) : Prop where
  swap : Switch P Q D
  answers : Answers w R
  done : Adapt.Good (send e R (first w)⁻¹) (limits e s) (lengths s) (initial w e) o

omit [DecidableEq V] in
theorem transported (e : V ≃ Fin n) (x : Fin n → K) (M : Sq K n) :
    (x ᵥ* M) ∘ e = (x ∘ e) ᵥ* M.submatrix e e := by
  classical
  ext i; exact (comp_equiv_dotProduct_comp_equiv x (fun j => M j (e i)) e).symm

omit [Fintype V] in
theorem fan_cast (e : V ≃ Fin n) (o : Adapt.Output K k n) (i : Fin k) :
    (fan (o.step i).hub (o.step i).norm).submatrix e e =
    fan (acts e o i).hub (acts e o i).row :=
  fan_view (C:=All) (e:=e) ⟨e.injective,fun _ => trivial,fun j _ => e.surjective j⟩
    (e.apply_symm_apply _) _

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
    (acts e o i).row = divided (acts e o i).hub (R i ᵥ* (basis w e o i)⁻¹) := by
  have h := a.done.row i i.isLt
  rw [← a.travel i i.isLt.le,← h.row]
  ext j; simp [acts,h.valid.2.1,divided]

end Plan
end
end FastLDMI.Response
