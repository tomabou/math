import NR15.Tariff.Loss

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


def light (C : ℕ) (v : ℕ) := if 2*v ≤ C then 1 else (0:ℕ)
def unit (M B v : ℕ) := if B < v then dyadic (v-B) + dyadic M + 1 else 0
variable {M : ℕ}

theorem light_le (C v : ℕ) : light C v ≤ 1 := by unfold light; split <;> omega
theorem unit_le {a b : ℕ} (r : a ≤ b) (T : ℕ) : unit M T a ≤ unit M T b := by
  have := dyadic_mono (Nat.sub_le_sub_right r T)
  unfold unit
  split <;> split <;> omega

theorem room {T C a : ℕ} (v : T < C) (r : a ≤ C) (w : C ≤ M) :
    dyadic a + 4 ≤ 4*unit M T C := by
  have := dyadic_mono (r.trans w)
  rw [unit,ite_eq_left v]
  omega

theorem saving {a b C T Q : ℕ}
    (e : T < C) (l : 0 < t) (g : a ≤ b) (j : b ≤ C)
    (q : 4*Q ≤ 3*C) (v : u ≤ 1) :
    dyadic a + light C a + light C b + (if b ≤ Q then u else 0) + 4*(t*unit M T b) ≤
      dyadic b + 4*(t*unit M T C) := by
  have h := dyadic_mono g
  by_cases r : 4*b ≤ 3*C
  · have f : unit M T b + 1 ≤ unit M T C := by
      have := dyadic_drop (a:=b-T) (b:=C-T) (by omega) (by omega)
      rw [unit,unit,ite_eq_left e]
      split <;> omega
    have k := Nat.mul_le_mul_left t f
    rw [Nat.mul_add,Nat.mul_one] at k
    have := light_le C a
    have := light_le C b
    split <;> omega
  have y := Nat.mul_le_mul_left t (unit_le (M:=M) j T)
  rw [ite_eq_right (show ¬ b ≤ Q by omega),show light C b = 0 from ite_eq_right (by omega)]
  unfold light
  split
  next x =>
    have := dyadic_drop (a:=a) (b:=b) (by omega) (by omega)
    omega
  omega

theorem stop {a C T u b : ℕ} (e : T < C) (l : 0 < t) (g : a ≤ C) (m : u ≤ 1) (w : C ≤ M) :
    dyadic a + light C a + light C b + 2*u ≤ dyadic b + 4*(t*unit M T C) := by
  have := room e g w
  have := light_le C a
  have := light_le C b
  have := Nat.le_mul_of_pos_left (unit M T C) l
  omega

theorem small {m : ℕ} (l : 8 ≤ m) (v : 3*m < 4*t) :
    4*((m+1)/2) ≤ 3*t := by omega

theorem thin_fee (p : Scale) (C : Set (Fin n)) (g : Fin n → Fin n) (e : i ∈ C) :
    flag (thin p C g) i = light (mass p C) (size p g i) := by simp [flag,thin,e,light]

theorem factor_unit (p : Scale) (C : Set (Fin n)) :
    factor p C = unit (mass p (Set.univ : Set (Fin n))) p.2.2 (mass p C) := rfl


end NR15.Balance
