import FastLDMI.Tier.Reform.Run

/-! # The exact basis, prices and first-meeting entries at each time -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Reform
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier TimeSplit
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j H N M u a : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)} {i : Fin k}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {o : Adapt.Output K k m} {U : Sweep.Tables K k m}
  {S₀ T₀ B C ε : ℝ} {g : Kernels}

variable {v : Archive K k m} {t : ℕ} {b d : Fin m}

def localFan (v : Archive K k m) (i : Fin k) :=
  fan (v.plan.step i).hub (v.plan.step i).norm

def basisAt (v : Archive K k m) :=
  Adapt.trace (fun (s : Adapt.Stage K m) R => fan s.hub s.norm * R) v.plan.step 1

def contactAt (v : Archive K k m) (t : ℕ) :=
  Table.inBasis (basisAt v t) (-v.matrix)

def priceAt (v : Archive K k m) (e : V ≃ Fin m) (q : V → ℤ) (D : Finset (Fin m)) :=
  Adapt.prices v.plan.step (start e q D)

@[simp] theorem basis_zero (v : Archive K k m) : basisAt v 0 = 1 := rfl

theorem basis_step (v : Archive K k m) (i : Fin k) :
    basisAt v (i.val+1) = localFan v i * basisAt v i.val :=
  Adapt.trace_step _ _ _ i

@[simp] theorem contact_zero (v : Archive K k m) : contactAt v 0 = -v.matrix := by
  simp [contactAt,Table.inBasis]

theorem contact_step (v : Archive K k m) (i : Fin k) :
    contactAt v (i.val+1) = Table.inBasis (localFan v i) (contactAt v i.val) := by
  rw [contactAt,basis_step,inBasis_mul,contactAt]

namespace Correct
omit [Fintype V]
variable (p : Correct e F q D R v.matrix v)
include p

theorem price (i : Fin k) (j : Fin m) :
    priceAt v e q D (i.val+1) j = if e.symm j ∈ (F i).item.scope then
      grow (priceAt v e q D i) (v.plan.step i).hub (F i).item.len j
    else priceAt v e q D i j := by
  have h := p.steps.row i i.isLt
  rw [priceAt,Adapt.prices,Adapt.trace_step,Adapt.Stage.pay_apply,h.zone,h.length]
  simp only [zone_at,lengths,Response.lengths,items]

theorem travel (i : Fin k) (u : t ≤ k) :
    Adapt.travel v.plan.step (R i) t = R i ᵥ* (basisAt v t)⁻¹ := by
  induction t with
  | zero => simp [Adapt.travel,Adapt.trace]
  | succ t ih =>
    let j : Fin k := ⟨t,u⟩
    rw [Adapt.travel,Adapt.trace_step _ _ _ j,← (p.steps.valid j j.isLt).applies,
      basis_step _ j,Matrix.mul_inv_rev,← vecMul_vecMul,← ih (Nat.le_of_succ_le u)]
    rfl

theorem pivot (i : Fin k) :
    Pivots (priceAt v e q D i) (R i ᵥ* (basisAt v i)⁻¹) (v.plan.step i).hub :=
  (p.travel i i.isLt.le) ▸ p.steps.pivots i

theorem row (i : Fin k) : (v.plan.step i).norm =
    trimFan (priceAt v e q D i) (v.plan.step i).hub (F i).item.len
      (divided (v.plan.step i).hub (R i ᵥ* (basisAt v i)⁻¹)) := by
  have z := p.steps.row i i.isLt
  rw [← p.travel i i.isLt.le,z.valid.2.1,z.extract,Adapt.selected_divided]
  rfl

theorem valid (i : Fin k) :
    Ready (priceAt v e q D i) (v.plan.step i).hub (v.plan.step i).norm := by
  rw [p.row]
  exact (p.pivot i).ready.trim _

theorem unit (u : t ≤ k) : IsUnit (basisAt v t).det := by
  induction t with
  | zero => simp
  | succ t ih =>
    let i : Fin k := ⟨t,u⟩
    rw [basis_step v i,det_mul]
    exact (fan_unit (p.valid i).unit).mul (ih (Nat.le_of_succ_le u))

theorem current (b : Alt v.matrix) (u : t ≤ k) :
    Sweep.current (-v.matrix) (Sweep.fans v.plan.rho (zones e F)) v.log.rows t =
    contactAt v t := by
  induction t with
  | zero => rw [Sweep.current_start,contact_zero]
  | succ t ih =>
    let i : Fin k := ⟨t,u⟩
    rw [Adapt.motion_change p.steps (alt_neg b) p.first i,contact_step _ i,
      ih (Nat.le_of_succ_le u)]
    rfl

theorem get (b : Alt v.matrix) (h : Trial.Ordered F) (y : Trial.Answers e F X D R)
    {x z : Fin m} (a : Sweep.Starts (zones e F) x z t) :
    v.log.contacts x z = contactAt v t x z := by
  rw [p.first.get (p.steps.local (nested h e) (support y) _) a,p.current b a.1]

theorem center (h : Trial.Ordered F) (y : Trial.Answers e F X D R) (i : Fin k) :
    e.symm (v.plan.step i).hub ∈ (F i).item.scope := by
  rw [← zone_at,← (p.steps.row i i.isLt).zone]
  exact (p.steps.scoped (nested h e) (support y) i.isLt).1

theorem localRow (h : Trial.Ordered F) (y : Trial.Answers e F X D R) (i : Fin k)
    (t : e.symm b ∉ (F i).item.scope) : (v.plan.step i).norm b = 0 := by
  have z := p.steps.row i i.isLt
  have m := p.steps.active (nested h e) (support y) (t:=i) i.isLt.le le_rfl
  have u : Adapt.travel v.plan.step (R i) i b = 0 := by
    by_contra j
    exact t ((zone_at ..).mp (m _ j))
  rw [z.valid.2.1,z.extract,divided,Pi.smul_apply,Adapt.selected_zero _ _ _ _ u,smul_zero]

end Correct

end
end FastLDMI.Tier.Reform
