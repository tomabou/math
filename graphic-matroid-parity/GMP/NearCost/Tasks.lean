import GMP.NearCost.Count

/-!
# Daily work other than rebuilding the auxiliary tour table
-/

namespace GMP.NearCost

open GMP.Panels GMP.Queries

variable {W E : Type}

def tasks (F : Thick.Device W E) (n k t c D : ℕ) :=
  Charge.ship n k t c + Press.width k t true * Tracks.cost (Time.width n) +
    F.cost n * Thick.radix n * (t*(k+1)+1) +
    D*(k+1)*(t+1)^3*(1+10*Time.width n) + 1000*(k+1) + 10000

theorem daily_eq (F : Thick.Device W E) (n k t c C e D : ℕ) :
    daily F n k t c C e D = tasks F n k t c D + Tour.Quick.rebuild C e n (2*k+1) t := by
  have wall : Press.wall k t true = Tracks.wall (2*t*(2*k+1)) := rfl
  rw [daily,tasks,Tour.Quick.rebuild,wall]
  omega

def quota (F : Thick.Device W E) (c D d : ℕ) :=
  Delta.fee c * 4 + 4*2^d + F.coefficient + D*10 + 1000 + 10000

private theorem swap (a v w : ℕ) : a*(4*v)*w = a*4*(w*v) := by ring

private theorem ship_bound (n k t c : ℕ) {r : ℕ} (h : 1 ≤ r) :
    Charge.ship n k t c ≤ Delta.fee c * 4 * (weight n r * visits k t) := by
  have first : Time.width n ≤ weight n r := Nat.le_of_lt (width_le _ h)
  rw [Charge.ship]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (width_count _ _)) first).trans_eq ?_
  exact swap _ _ _

private theorem track_bound (n k t : ℕ) {r d : ℕ} (le : d ≤ r)
    (poly : ∀ w, Tracks.cost w ≤ (w+2)^d) :
    Press.width k t true * Tracks.cost (Time.width n) ≤
      4*2^d * (weight n r * visits k t) := by
  refine (Nat.mul_le_mul (width_count _ _) ((poly _).trans (price_le _ le))).trans_eq ?_
  rw [Nat.mul_mul_mul_comm,Nat.mul_comm (visits k t)]

private theorem atlas_bound (n k t D : ℕ) {r : ℕ} (h : 1 ≤ r) :
    D*(k+1)*(t+1)^3*(1+10*Time.width n) ≤
      D*10 * (weight n r*visits k t) := by
  have hw : 1+10*Time.width n ≤ 10*weight n r := by have := width_le n h; omega
  rw [Nat.mul_assoc D (k+1)]
  change D*visits k t*(1+10*Time.width n) ≤ _
  refine (Nat.mul_le_mul_left _ hw).trans_eq ?_
  rw [Nat.mul_mul_mul_comm,Nat.mul_comm (visits k t)]

theorem tasks_bound (F : Thick.Device W E) (c D : ℕ) :
    ∃ J r, ∀ n k t, tasks F n k t c D ≤ J*(weight n r*visits k t) := by
  obtain ⟨d,poly⟩ := Tracks.cost_poly
  let r := d+F.exponent+1
  have one : 1 ≤ r := by unfold r; omega
  refine ⟨quota F c D d,r,?_⟩
  intro n k t
  have cover : k+1 ≤ weight n r*visits k t :=
    (row_count _ _).trans (Nat.le_mul_of_pos_left _ (weight_pos _ _))
  have refresh : F.cost n * Thick.radix n * (t*(k+1)+1) ≤
      F.coefficient * (weight n r * visits k t) := by
    rw [← Nat.mul_assoc F.coefficient]
    exact Nat.mul_le_mul (device_le F n (by unfold r; omega)) (write_count _ _)
  simp only [tasks,quota,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (ship_bound _ _ _ _ one)
      (track_bound _ _ _ (show d ≤ r by unfold r; omega) poly)) refresh)
    (atlas_bound _ _ _ _ one)) (Nat.mul_le_mul_left _ cover))
    (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (Nat.succ_pos _) cover))

end GMP.NearCost
