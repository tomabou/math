import FastLDMI.Numeric.Limits
import FastLDMI.ScalingQuota

/-!
# Dyadic terminal ranges and the stopping test of an observation period

The first scan doubles an index until the largest power of two at most
the initial live count is reached. The second increments a width until
its product with the square of that index reaches the size parameter.
Logarithm and division occur only in the correctness proof.
-/

namespace FastLDMI.Numeric

open Scaling

abbrev Zone := ℕ × Bool × Option ℕ

namespace Zone

def floor (t : ℕ) := 2^t.log2
def span (n T : ℕ) := (n-1)/(T*T)+1

def make (n M Q t : ℕ) : Zone :=
  let T := floor t
  (T,decide (128*M < t),
    if 128*M < t then some 1 else if Q ≤ T then some (span n T) else none)

def high (z : Zone) := z.2.1
def cap (z : Zone) := z.2.2
def marked (z : Zone) := z.cap.isSome

/-- Cut after a crossing search, using only scalar comparisons. -/
def stay (z : Zone) (M initial u : ℕ) :=
  63*initial ≤ 64*u ∧ z.1 ≤ u ∧ (z.high = false ∨ 128*M < u)

instance (z : Zone) (M initial u : ℕ) : Decidable (z.stay M initial u) := by
  unfold stay; infer_instance

def rank (M t : ℕ) : ℕ := t.log2 + if 128*M < t then 1 else 0

def doubling (n t : ℕ) :=
  (List.finRange n).foldl (fun m _ => if 2*m ≤ t then 2*m else m) 1

def increments (n target T : ℕ) :=
  (List.finRange n).foldl (fun w _ => if w*(T*T) < target then w+1 else w) 1

def compute (n target M Q t : ℕ) : Zone :=
  let T := doubling n t
  (T, decide (128*M < t), if 128*M < t then some 1 else
    if Q ≤ T then some (increments n target T) else none)

variable {n t M Q u T : ℕ}

theorem floor_pos (t : ℕ) : 0 < floor t := Nat.pow_pos (by decide)

theorem floor_le (ht : 0 < t) : floor t ≤ t := Nat.log2_self_le (by omega)

theorem below (t : ℕ) : t < 2 * floor t := by
  rw [floor,Nat.mul_comm,← Nat.pow_succ]
  exact Nat.lt_log2_self

theorem proper (n M Q t : ℕ) : Tree.Proper (make n M Q t).cap := by
  simp only [Tree.Proper,make,cap]
  split_ifs <;> simp [span]

theorem span_cover (ht : 0 < T) : n ≤ span n T * (T*T) := by
  have a := Nat.div_lt_iff_lt_mul (Nat.mul_pos ht ht) (x:=n-1) (y:=span n T)
  have := a.mp (Nat.lt_succ_self _)
  omega

theorem span_upper (n T : ℕ) :
    span n T * (T*T) ≤ n + T*T := by
  rw [span,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_right ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)) _

theorem doubling_eq (ht : t ≤ n) : doubling n t = floor t := by
  have step (i : ℕ) :
      (if 2*2^(min i t.log2) ≤ t then 2*2^(min i t.log2) else 2^(min i t.log2)) =
      2^(min (i+1) t.log2) := by
    rw [Nat.mul_comm 2,← Nat.pow_succ]
    by_cases h : i < t.log2
    · rw [min_eq_left h.le,min_eq_left h]
      exact if_pos ((Nat.le_log2 (show t ≠ 0 by rintro rfl; simp at h)).mp h)
    · rw [min_eq_right (by omega),min_eq_right (by omega)]
      exact if_neg (Nat.not_le_of_lt Nat.lt_log2_self)
  have scan (is : List (Fin n)) :
      is.foldl (fun m _ => if 2*m ≤ t then 2*m else m) 1 = 2^(min is.length t.log2) := by
    induction is using List.reverseRecOn with
    | nil => simp
    | append_singleton is i ih =>
      rw [List.foldl_append,ih,List.length_append,List.length_singleton]
      exact step _
  rw [doubling,scan,List.length_finRange,min_eq_right ((Nat.log2_le_self t).trans ht)]
  rfl

theorem increments_eq (ht : 0 < T) : increments n n T = span n T := by
  have bound : 0 < T*T := Nat.mul_pos ht ht
  have step (i : ℕ) :
      let a := min (i+1) (span n T)
      (if a*(T*T) < n then a+1 else a) = min (i+1+1) (span n T) := by
    dsimp only
    by_cases h : i+1 < span n T
    · have l : i+1 ≤ (n-1)/(T*T) := Nat.le_of_lt_succ h
      have ne : n ≠ 0 := by rintro rfl; simp at l
      have a := (Nat.le_div_iff_mul_le bound).mp l
      rw [min_eq_left h.le,if_pos (by omega),min_eq_left h]
    · rw [min_eq_right (by omega),min_eq_right (by omega),
        if_neg (Nat.not_lt_of_ge (span_cover ht))]
  have scan (is : List (Fin n)) :
      is.foldl (fun w _ => if w*(T*T) < n then w+1 else w) 1 =
        min (is.length+1) (span n T) := by
    induction is using List.reverseRecOn with
    | nil => simp [span]
    | append_singleton is i ih =>
      rw [List.foldl_append,ih,List.length_append,List.length_singleton]
      exact step _
  have h := Nat.div_le_self (n-1) (T*T)
  rw [increments,scan,List.length_finRange,min_eq_right (by unfold span; omega)]

theorem compute_eq (ht : t ≤ n) : compute n n M Q t = make n M Q t := by
  simp only [compute,doubling_eq ht,increments_eq (floor_pos t),make]

theorem rank_mono (M : ℕ) (le : u ≤ t) : rank M u ≤ rank M t := by
  have := Quota.log_mono le
  unfold rank
  split_ifs <;> omega

theorem rank_le (M : ℕ) (le : t ≤ n) : rank M t ≤ bits n := by
  have := Quota.log_mono le
  unfold rank bits
  split <;> omega

theorem exits (_ht : 0 < t) (le : u ≤ t)
    (cut : ¬ (make n M Q t).stay M t u) :
    64*u ≤ 63*t ∨ rank M u < rank M t := by
  by_cases h : 64*u ≤ 63*t
  · exact Or.inl h
  right
  have hu : u ≠ 0 := by omega
  have l := Quota.log_mono le
  by_cases ll : u.log2 < t.log2
  · unfold rank
    split_ifs <;> omega
  have f : floor t ≤ u := (Nat.le_log2 hu).mp (by omega)
  simp only [stay,high,make,decide_eq_false_iff_not] at cut
  unfold rank
  split_ifs <;> omega

theorem same (le : u ≤ t) (stay : (make n M Q t).stay M t u) :
    make n M Q u = make n M Q t := by
  have hu : 0 < u := (floor_pos t).trans_le stay.2.1
  have l : t.log2 ≤ u.log2 := (Nat.le_log2 (by omega)).mpr stay.2.1
  have f : floor t = floor u := congrArg (fun k => 2^k) (le_antisymm l (Quota.log_mono le))
  have p : 128*M < t ↔ 128*M < u := by
    have e := stay.2.2
    simp only [high,make,decide_eq_false_iff_not] at e
    omega
  simp [make,f,p]

end Zone
end FastLDMI.Numeric
