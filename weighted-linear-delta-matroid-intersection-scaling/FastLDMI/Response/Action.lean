import FastLDMI.Response.Adapt

/-! # Each new basis obeys the new partition -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Response.Plan
open Polar Arbor Unroll Replay MM MM.Schur TimeSplit
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n k : ℕ} {P Q : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {e : V ≃ Fin n} {R : Matrix (Fin k) V K} {w : Path P D s}
  {o : Adapt.Output K k n} {t : ℕ}

variable (a : Plan Q w e R o)
include a

theorem normalized (i : Fin k) : (acts e o i).row (acts e o i).hub = 1 := by
  rw [a.row]; exact (a.pivot i).ready.unit

theorem unit (h : t ≤ k) : IsUnit (basis w e o t).det := by
  induction t with
  | zero => exact (leaves w a.swap).invertible
  | succ t ih =>
    rw [step _ _ _ (⟨t,h⟩ : Fin k),det_mul]
    exact (fan_unit (a.normalized _)).mul (ih (by omega))

theorem local_after (i : Fin k)
    (b : LocalTo (w.x i).m (basis w e o i)) :
    Correct P D (s i) (acts e o i) (w.L (i.val+1)) (basis w e o i) (prices w e o i) :=
  (a.answers i).correct (a.unit i.isLt.le) (new_local w i le_rfl b) (a.pivot i) (a.row i)

theorem block (h : t ≤ k) : LocalTo (w.x t).m (basis w e o t) := by
  induction t with
  | zero => exact (leaves w a.swap).block
  | succ t ih =>
    let i : Fin k := ⟨t,h⟩
    have b := ih (Nat.le_of_succ_le h)
    have c := a.local_after i b
    rw [step w e o i]
    apply LocalTo.mul _ (show LocalTo (w.x (i.val+1)).m (basis w e o i) from
      fun _ _ z => (w.step i).finer (b z))
    intro j k g
    by_cases v : j = (acts e o i).hub
    · subst j
      rw [fan,updateRow_self] at g
      exact w.together c.hub (c.row _ g)
    rw [fan,updateRow_ne v,one_apply] at g
    split at g
    · congr 1
    contradiction

theorem correct (i : Fin k) :
    Correct P D (s i) (acts e o i) (w.L (i.val+1)) (basis w e o i) (prices w e o i) :=
  a.local_after i (a.block i.isLt.le)

end
end FastLDMI.Response.Plan
