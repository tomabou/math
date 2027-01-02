import NR53.LadderSwingLast

/-! The subsequence of clock replies used at stops satisfies exactly the tie-list hypotheses. Intermediate commands are allowed to take arbitrary time and change other state. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}

section
open Pilot

inductive Dated : Cabinet F → List Alarm.Record → Prop
  | nil {x : Cabinet F} : Dated x []
  | cons {x : Cabinet F} {ds : List Alarm.Record} {d : Alarm.Record} {π : Plan}
      (positive : 0 < leftTime x) (ties : Output π x d)
      (rest : Dated (hopBack x) ds) : Dated x (d::ds)

variable {S : Type} {p : Relay.Scan F} {q : Driver F S} {h : History F S}
  {M N H c r k : ℕ} {x : Cabinet F}

end

/-! The inputs for consecutive calls are the snapshots at the dated stops. The mutable control state is threaded through the actual Code runs, including the final stop. -/
section
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot

def destination : Cabinet F → ℕ → Cabinet F
  | x, 0 => x
  | x, k+1 => destination (hopBack x) k

def AlignedSteps {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
    (w : Look R x P) (base : Mem ℕ) : ℕ → Prop
  | 0 => True
  | k+1 => w.Conforms base ∧ ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
      AlignedSteps y base k
termination_by k => k

theorem Dated.pos (a : Dated x (d::ds)) : 0 < leftTime x := by
  cases a with
  | cons e => exact e

def sideFee (g : UnitScan F) (n : ℕ) (x : Cabinet F) (k : ℕ) :=
  (g.A+3*g.C)*(k*((n+1)*(logFactor n+1))+bankPairs n x k+(x.1.1.1.1.1.2+1)*(n+1))

theorem side_step (g : UnitScan F) (n k : ℕ)
    (a : 0 < leftTime x) (b : 0 < leftTime (hopBack x)) :
    sideFee g n x (k+1) = stepFee g n (ratePairs n x)+sideFee g n (hopBack x) k := by
  have z : (hopBack x).1.1.1.1.1.2 = x.1.1.1.1.1.2 := rfl
  simp only [sideFee,stepFee,z,bankPairs_step a b]
  ring

theorem side_last (g : UnitScan F) (n : ℕ) (x : Cabinet F) :
    stepFee g n ((x.1.1.1.1.1.2+1)*(n+1)) ≤ sideFee g n x 1 := by
  apply Nat.mul_le_mul_left
  rw [one_mul]
  omega

/-! All prefixes of valid records compute the same contact data as the static recurrence. -/
section

theorem Dated.shorter (h : Dated x ds) (k : ℕ) : Dated x (ds.take k) := by
  induction h generalizing k with
  | nil => simp;exact .nil
  | cons a b _ ih =>
    cases k with
    | zero => simp;exact .nil
    | succ k =>
      rw [List.take_succ_cons]
      exact .cons a b (ih k)

theorem Dated.endpoint (h : Dated x ds) :
    destination x ds.length = (tick^[ds.length]) x := by
  induction h with
  | nil => rfl
  | cons a b h ih =>
    rw [List.length_cons,destination,ih,Function.iterate_succ_apply]
    have e : tick _ = hopBack _ := ite_eq_right a.ne'
    rw [e]

include w

theorem aligned_mono (h : w.AlignedSteps base i) (l : j ≤ i) :
    w.AlignedSteps base j := by
  induction j generalizing U H D R x P i with
  | zero => rw [AlignedSteps]; trivial
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [AlignedSteps] at h ⊢
      exact ⟨h.1,fun y => ih y (h.2 y) (Nat.le_of_succ_le_succ l)⟩

end

/-! Charge each incidence in the extra phase once per velocity change, plus one rectangular final allowance. -/
section
variable {S : Type} {p : Relay.Scan F} {q : Driver F S} {h : History F S}
  {M N L c r k : ℕ}

theorem units_room (n i : ℕ) :
    i*(logFactor n+1) ≤ 100*(i*(logFactor n+1)^2) :=
  (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) :
    i*(logFactor n+1) ≤ i*((logFactor n+1)*(logFactor n+1))).trans
    (by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by decide))

include w

end

end

end NR53.Front.Look
