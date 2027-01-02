import NR15.Tariff.Alter
import NR53.LiningMove
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Balance

open NR53 NR53.Front NR53.Phys NR53.Repair NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR15.Ridge NR15.Mouth NR15.Descent NR15.Handoff Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b d h k l H N R t u : ℕ}
  {p : Scale} {S E C U V : Set (Fin n)} {i j m : Fin n}
  {a a₀ a₁ a₂ : Deck F n} {f : Mem Bool} {z z' : Cabinet F}
  {g g' : Fin n → Fin n} {χ : Fin n → Bool} {L L₁ L₂ : List (Stroke F n)}
  {Y : Type} {q : Fin n → Y} {G D : Matrix (Fin n) (Fin n) F}
  {X₀ K : Type} [Fintype X₀] [Fintype K] {B : Family F (Fin n) X₀} {A : Hubs B K}
  {P : K → FamilyOut F (Fin n)} {w : Look A z P} {e : Stroke F n}
  {π σ : Fin n → ℤ}
variable {δ μ : Fin n → ℕ} {φ : Set (Fin n) → ℕ}

theorem post (w : Look A z P) (m : (stroke w).Valid) (i : Fin n)
    (φ : Set (Fin n) → ℕ) :
    Meter.value φ (deck n (hopBack z)) i ≤ Meter.value φ (crest w) i := by
  by_cases e : Ridge.release w i
  · have y : (stroke w).fall i = 1 := ite_eq_left e
    have r := raised φ m.down m.fixed (open_yes w e).1 y
    exact (Nat.le_add_right _ _).trans r.ge
  have y : (stroke w).fall i = 0 := ite_eq_right e
  have r : Meter.value φ (crest w) i = Meter.value φ (deck n (hopBack z)) i := by
    have l : (crest w).pole i = (deck n (hopBack z)).pole i := by
      change w.stored i = piles n (hopBack z) i
      exact (w.hold_stack e (show i ∈ w.groupOf i from rfl)).symm
    unfold Meter.value
    change (∑ d ∈ range (high (stroke w).peak i), _) = _
    rw [m.down.height,y,Nat.add_zero]
    refine sum_congr rfl fun d h => ?_
    have q := m.down.scope m.fixed (mem_range.mp h).le
    rw [y,Nat.add_zero] at q
    change zone (crest w) d i = zone (deck n (hopBack z)) d i at q
    rw [Meter.bill,Meter.bill,q,l]
  exact r.ge

theorem flat (w : Look A z P) (m : (stroke w).Valid) (e : ¬Ridge.release w i) :
    zone (crest w) 0 i = part (deck n (hopBack z)).pin i := by
  have h := m.down.scope m.fixed (i:=i) (Nat.zero_le _)
  have t : (stroke w).fall i = 0 := ite_eq_right e
  rw [t,Nat.zero_add,Meter.zero (stroke w).right] at h
  exact h

theorem hot_off (w : Look A z P) (e : w.guide.stage.level i = 2) :
    ¬Ridge.release w i := by
  intro q
  have v := ((StepView.marked w i).mp q).1
  omega


end NR15.Balance
