import NR53.ViewRun

/-! Bound the charged scan operations by the length of the recorded event list. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge

variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}

def eventBudget (n : ℕ) (x : Cabinet F) (M N k : ℕ) :=
  k*(n+1)+1728*(M*N)+(582+2*logFactor n)*(x.1.1.1.1.1.2+1)*(n+1)

theorem event_room (n : ℕ) (x : Cabinet F) (M N k : ℕ) :
    k*(n+1)+39*(x.1.1.1.1.1.2+1)*(n+1) ≤ eventBudget n x M N k := by
  unfold eventBudget
  exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by omega)))

include w in
theorem side_events (g : UnitScan F) (o : Ordered n x) (M N k : ℕ) :
    sideFee g n x k ≤ scanUnits n (g.A+3*g.C) (eventBudget n x M N k) := by
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (units_room n _)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (event_room n x M N k))
  rw [add_mul (k * _),← mul_assoc k,add_assoc]
  refine Nat.add_le_add le_rfl ?_
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact (Nat.add_le_add_right (w.state.quota o _) _).trans_eq (by ring)

theorem spent_events (c : Device F) (r n k t M N : ℕ) (x : Cabinet F)
    (b : t ≤ scanUnits n (c.g.B+(c.g.A+3*c.g.C)) (eventBudget n x M N k)) :
    spentOn c r n x.1.1.1.1.1.2 k t ≤
    (r+1)*scanUnits n c.rate (eventBudget n x M N k) := by
  have p := (event_room n x M N k).trans
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (units_room n _))
  refine spentOn_le c _ _ _ _ _ _ ?_ ((Nat.le_add_right _ _).trans p) b
  rw [mul_comm (n+1)]
  refine le_trans ?_ ((Nat.le_add_left _ _).trans p)
  rw [mul_assoc 39]
  exact Nat.le_mul_of_pos_left _ (by decide)

end NR53.Front.Look
