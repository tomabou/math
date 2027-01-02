import NR15.Tariff.Fall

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

theorem cold (w : Look A z P) (m : (stroke w).Valid) (e : w.guide.stage.level i ≠ 2)
    (φ : Set (Fin n) → ℕ) :
    Meter.value φ (deck n (hopBack z)) i ≤ Meter.value φ (deck n z) i := by
  have l : ¬Recording.newFrame w.guide i := fun t => e t.1
  have j : ((crest w).pole i).1 ≤ ((deck n z).pole i).1 + 0 := by
    change (w.stored i).1 ≤ (piles n z i).1+0
    rw [w.cold_store e]
    split
    · exact Nat.sub_le .. 
    exact le_rfl
  have y := shift m.up m.fixed (stay w l).1 (ite_eq_right l) j φ
  rw [zero_mul,add_zero] at y
  exact (post w m i φ).trans y

theorem hot (w : Look A z P) (m : (stroke w).Valid) (e : w.guide.stage.level i = 2)
    (φ : Set (Fin n) → ℕ) :
    Meter.value φ (deck n (hopBack z)) i ≤ Meter.value φ (deck n z) i +
      elapsed z * φ (part (deck n (hopBack z)).pin i) := by
  have l := flat w m (hot_off w e)
  rw [← l]
  apply (post w m i φ).trans
  by_cases a : Recording.newFrame w.guide i
  · have r := raised φ m.up m.fixed (rise w a).1 (ite_eq_left a)
    have y : ((stroke w).peak.pole i).1 = elapsed z := by
      have t : w.stored i = Pile.add (piles n z i) (elapsed z) (Wedge.home A i).val
          (w.guide.coeff i) (Repair.printed z) i.val := Recording.push_at w.guide _ a
      change (w.stored i).1 = _
      rw [t]
      rfl
    rw [y] at r
    exact r.le
  have j : ((crest w).pole i).1 ≤ ((deck n z).pole i).1 + elapsed z := by
    change (w.stored i).1 ≤ (piles n z i).1+elapsed z
    have o : Save.Fused w.guide (w.guide.toHead i) := by
      by_contra t
      exact a ⟨e,t⟩
    rw [Look.stored,Save.record,ite_eq_left o]
    change longer (piles n z i).1 (elapsed z) ≤ _
    unfold longer
    split <;> omega
  exact shift m.up m.fixed (stay w a).1 (ite_eq_right a) j φ

theorem hot_size (w : Look A z P) (m : (stroke w).Valid) (e : w.guide.stage.level i = 2)
    (p : Scale) : size p (deck n z).pin i ≤ size p (deck n (hopBack z)).pin i := by
  apply Mouth.monotone
  rw [← flat w m (hot_off w e),Meter.zero]
  intro j u
  change (stroke w).peak.pin j = (stroke w).peak.pin i
  have t : (stroke w).left.pin j = (stroke w).left.pin i := u
  rw [← m.up.nests j,t,m.up.nests]


end NR15.Balance
