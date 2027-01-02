import NR15.Tariff.Weights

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
open NR15.Meter

theorem raised (f : Set (Fin n) → ℕ) (q : Bump a a₁ δ) (v : ∀ i, a₁.pin (a₁.pin i) = a₁.pin i)
    (x : Raised a a₁ i) (h : δ i = 1) :
    Meter.value f a₁ i = Meter.value f a i + (a₁.pole i).1*f (zone a₁ 0 i) := by
  unfold Meter.value
  rw [q.height,h,sum_range_succ',add_comm]
  have e : Meter.bill f a₁ i 0 = (a₁.pole i).1*f (zone a₁ 0 i) := rfl
  rw [e,add_comm]
  refine congrArg (· + _) (sum_congr rfl ?_)
  intro d g
  have m := mem_range.mp g
  have y := q.scope v m.le
  rw [h] at y
  rw [Meter.bill,Meter.bill,y]
  congr 1
  cases d with
  | zero => exact x.prev.len.symm
  | succ d => rw [Ridge.duration,Ridge.duration,cell_step x.prev (Nat.lt_of_succ_lt m)]


theorem shift (q : Bump a a₁ δ) (v : ∀ i, a₁.pin (a₁.pin i) = a₁.pin i)
    (x : Still a a₁ i) (h : δ i = 0) (g : (a₁.pole i).1 ≤ (a.pole i).1+t)
    (φ : Set (Fin n) → ℕ) :
    Meter.value φ a₁ i ≤ Meter.value φ a i + t * φ (zone a₁ 0 i) := by
  unfold Meter.value
  rw [q.height,h,Nat.add_zero]
  by_cases e : high a i = 0
  · simp [e]
  have y (d) (l : d < high a i) : zone a₁ d i = zone a d i := by
    have b := q.scope v l.le
    rwa [h,Nat.add_zero] at b
  have j (d) (l : d < high a i) (z : d ≠ 0) : Meter.bill φ a₁ i d = Meter.bill φ a i d := by
    rw [Meter.bill,Meter.bill,y d l]
    cases d with
    | zero => contradiction
    | succ d =>
      simp only [Ridge.duration,cell,x.2]
  have l := Finset.mem_range.mpr (Nat.pos_of_ne_zero e)
  rw [← Finset.add_sum_erase _ _ l,← Finset.add_sum_erase _ (Meter.bill φ a i) l]
  have g₀ : (∑ d ∈ (range (high a i)).erase 0, Meter.bill φ a₁ i d) =
      ∑ d ∈ (range (high a i)).erase 0, Meter.bill φ a i d :=
    sum_congr rfl (fun d l => j d (mem_range.mp (mem_erase.mp l).2) (mem_erase.mp l).1)
  rw [g₀,Meter.bill,Meter.bill,← y 0 (mem_range.mp l),Ridge.duration,Ridge.duration]
  have u := Nat.mul_le_mul_right (φ (zone a₁ 0 i)) g
  rw [Nat.add_mul] at u
  omega


end NR15.Balance
