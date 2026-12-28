import GMP.Queries.Bounds.Fit
import GMP.Time.Scale

/-!
# Size of the numeric keys used by the three calendar hierarchies

The six outputs of the checked parameter calculator and the number of
reserved row addresses are bounded by fixed powers of the vertex count.
The exponent for the latter bound absorbs the constant number of levels.
-/

namespace GMP.Audit.Calendar

open GMP.Queries GMP.Queries.Levels

variable {n m ℓ p w z j X : ℕ} {s : Frame}

theorem top (hn : 0 < n) : (2:ℕ)^Time.width n ≤ 4*n :=
  (show (2:ℕ)^Time.width n ≤ 2*(2*n) from rounded (by omega : 0 < 2*n)).trans
    (by omega)

def degree (z j : ℕ) := z*22 + (2*digits z+1)*j + 4

theorem width_le (z j : ℕ) (hw : 0 < w) : bitCount z j w ≤ w * degree z j := by
  unfold degree bitCount
  rw [Nat.mul_add,Nat.mul_add]
  have a := Nat.le_mul_of_pos_left ((2*digits z+1)*j) hw
  omega

theorem rounded_width (hn : 0 < n) (z j : ℕ) :
    2^bitCount z j (Time.width n) ≤ (4*n)^degree z j := by
  refine (Nat.pow_le_pow_right (by decide : 0 < 2)
    (width_le z j (Time.width_pos hn))).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (top hn) _

theorem scalar_max (hn : 0 < n) (z : ℕ) :
    magnitude (Time.width n) z ^ 22 ≤ (4*n)^(z*22) := by
  unfold magnitude
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (top hn) _) _

def Limited (M : ℕ) (q : Schedule.Sizes) : Prop :=
  q.1.1 ≤ M ∧ q.1.2.1 ≤ M ∧ q.1.2.2 ≤ M ∧
  q.2.1 ≤ M ∧ q.2.2.1 ≤ M ∧ q.2.2.2 ≤ M

theorem limits (r : Major s X) (v : Kind) (j : ℕ) {M : ℕ} (b : X^22 ≤ M) :
    Limited M (Schedule.sizes s v (s.W v j)) := by
  have one : X ≤ M := (Nat.le_self_pow (by decide : (22:ℕ) ≠ 0) X).trans b
  have le {t : ℕ} (h : t ≤ 22) : X^t ≤ M :=
    (Nat.pow_le_pow_right r.positive h).trans b
  have f : s.factor v ≤ X := by
    cases v <;> first | exact r.length | exact r.positive
  refine ⟨((s.horizon v j).trans r.horizon).trans one,
    (Nat.pow_le_pow_left r.ratio 16).trans (le (by decide)),
    (r.occupied v j).trans b,
    (r.extent v j).trans (le (by decide)),
    (r.past v).trans (le (by decide)),?_⟩
  exact (Nat.mul_le_mul r.arity f).trans (by rw [← sq]; exact le (by decide))

theorem computed (h : Bounds.Input n m ℓ p) (v : Kind) (i L t : ℕ) :
    let s := Bounds.frame (Time.width n) ℓ p
    let r := Schedule.compute v i (Schedule.packet s L t)
    Limited ((4*n)^(Bounds.exponent*22)) r.1 ∧ r.2 ≤ 118+12*Time.width n := by
  have a := h.fits
  obtain ⟨out,cost⟩ := Schedule.compute_spec (Bounds.frame (Time.width n) ℓ p) v i L t
  dsimp only
  rw [out]
  refine ⟨limits a.major v i (scalar_max h.vertices _),cost.trans ?_⟩
  have u := a.top
  have b := a.step.le.trans (stride_le _)
  omega

theorem slots_bound (h : Bounds.Input n m ℓ p) :
    Schedule.pools Bounds.exponent (Bounds.entries n m (Time.width n)) * 8 + 1 ≤
      (4*n)^degree Bounds.exponent 8192 :=
  (count_width h.fits.slots (j := 8192) le_rfl).trans
    (rounded_width h.vertices _ _)

end GMP.Audit.Calendar

