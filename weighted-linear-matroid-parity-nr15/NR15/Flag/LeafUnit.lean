import NR15.Flag.LeafConsent
import NR15.Flag.LeafFlow
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}


open Skew Skew.Hubs Wedge
structure LayerUnitScan (F : Type) [Field F] [DecidableEq F] where
  lane : Code F (LaneInput F) (Instructions F)
  ranked : Code F (RankInput F) (Cursor F)
  transfer : Code F (CarryInput F) (Carried F)
  A : ℕ
  B : ℕ
  C : ℕ
  first : ∀ a : LaneInput F, ∃! y : Instructions F × ℕ,
    Returns lane a y.1 y.2 ∧ y.1 = fullInstructions a ∧ y.2 ≤ A*(a.1.2.2.1+1)
  second : ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} (w : Look R x P)
      {π : Alarm.Plan} {d : Alarm.Record}, Output π x d →
      ∀ {ρ : Fin n → ℕ} {Z : Fin n → Finset w.peel.Free} {r p base : Mem ℕ}
        {Y : Mem Bool} {old : Mem ℕ} {S : Shifts F},
        w.PreparedAt ρ Z r p base Y old S → ∀ (V : w.afterHubs.Resolution),
        ∃ u v f b k t a cost, w.Computed ranked B d ρ Z r p Y old S V u v f b k t a cost
  third : ∀ a : CarryInput F, ∃! y : Carried F × ℕ, Returns transfer a y.1 y.2 ∧
    y.1 = carryNext a ∧ y.2 ≤ C * carryBill a

theorem unit_scan_layer (F : Type) [Field F] [DecidableEq F] : Nonempty (LayerUnitScan F) := by
  obtain ⟨p,A,m⟩ := full_instructions_program F
  obtain ⟨q,B,s⟩ := ranked_machine F
  obtain ⟨r,C,t⟩ := carry_program F
  refine ⟨p,q,r,A,B,C,m,?_,t⟩
  intro n U H inst D R x P w π d e ρ Z r p base Y old S j V
  obtain ⟨u,v,f,b,k,t,a,c,h,_⟩ := s w e j V
  exact ⟨u,v,f,b,k,t,a,c,h⟩

def LayerUnitScan.step (g : LayerUnitScan F) := swing g.lane g.ranked g.transfer

def stepFee_layer (g : LayerUnitScan F) (n z : ℕ) :=
  (g.A+3*g.C)*((n+1)*(logFactor n+1)+z)

theorem step_fee_layer {g₁ : LayerUnitScan F} {n j t c l d : ℕ}
    (e : j ≤ g₁.A*(n+1)) (b : l ≤ g₁.C*t)
    (y : t ≤ 3*((n+1)*(logFactor n+1)+d)) :
    j + (c+l) ≤ c + stepFee_layer g₁ n d := by
  unfold stepFee_layer
  have h := b.trans (Nat.mul_le_mul_left _ y)
  nlinarith [Nat.zero_le (g₁.A*d),Nat.zero_le (g₁.A*(n+1)*logFactor n)]

variable {x : Cabinet F}
def sideFee_layer (g : LayerUnitScan F) (n : ℕ) (x : Cabinet F) (k : ℕ) :=
  (g.A+3*g.C)*(k*((n+1)*(logFactor n+1))+bankPairs n x k+(x.1.1.1.1.1.2+1)*(n+1))

theorem side_step_layer (g : LayerUnitScan F) (n k : ℕ)
    (a : 0 < leftTime x) (b : 0 < leftTime (hopBack x)) :
    sideFee_layer g n x (k+1) = stepFee_layer g n (ratePairs n x)+sideFee_layer g n (hopBack x) k := by
  have z : (hopBack x).1.1.1.1.1.2 = x.1.1.1.1.1.2 := rfl
  simp only [sideFee_layer,stepFee_layer,z,bankPairs_step a b]
  ring

theorem side_last_layer (g : LayerUnitScan F) (n : ℕ) (x : Cabinet F) :
    stepFee_layer g n ((x.1.1.1.1.1.2+1)*(n+1)) ≤ sideFee_layer g n x 1 := by
  apply Nat.mul_le_mul_left
  rw [one_mul]
  omega


open Pilot
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P)
open Branched.Rescan.Period
include w in
theorem full_side (g : LayerUnitScan F) (o : Layered n x) (M N k : ℕ) :
    sideFee_layer g n x k ≤ scanUnits n (g.A+3*g.C) (eventBudget n x M N k) := by
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (units_room n _)
  refine le_trans ?_ (Nat.mul_le_mul_right _ (event_room n x M N k))
  rw [add_mul (k * _),← mul_assoc k,add_assoc]
  refine Nat.add_le_add le_rfl ?_
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact (Nat.add_le_add_right (w.state.quota_layer o _) _).trans_eq (by ring)


end NR53.Front.Look
