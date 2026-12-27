import SCBits

/-!
# Schoolbook multiplication and restoring division on words

Scan the first argument from its most significant end. Multiplication
doubles the partial product and adds a copy of the multiplier if needed.
Division doubles the remainder, includes the next dividend bit, and chooses
the next quotient bit from the borrow of a single subtraction.
-/

set_option autoImplicit false
namespace BoundedRank.Binary

variable {n w : ℕ}

def mulFinish (p : Bool × Bits w × Bits w) : Bits w :=
  let s := (ripple false (p.2.2,p.2.2,false)).1
  if p.1 then (ripple false (s,p.2.1,false)).1 else s

def times : {n : ℕ} → Bits n × Bits w → Bits w
  | 0, _ => blank w
  | _+1, p => mulFinish (low p.1,p.2,times (high p.1,p.2))

theorem times_fit {x : Bits n} {y : Bits w} (h : value x * value y < 2^w) :
    value (times (x,y)) = value x * value y := by
  induction n with
  | zero => simp [times,value]
  | succ n ih =>
    rw [value_succ x,Nat.add_mul,Nat.mul_assoc] at h ⊢
    let t := times (high x,y)
    have ht : value t = value (high x) * value y := ih (x := high x) (by omega)
    let s := (ripple false (t,t,false)).1
    have hzero := Bool.toNat_false
    have hs : value s = value t + value t + false.toNat := add_fit (by omega)
    rw [times]
    change value (if low x then (ripple false (s,y,false)).1 else s) = _
    cases hb : low x <;> simp only [hb,Bool.toNat_false,Bool.toNat_true,
      if_false,if_true,Bool.false_eq_true,Nat.zero_mul,Nat.one_mul] at h ⊢
    · omega
    · rw [add_fit (by omega)]
      omega

def divFinish (p : Bool × Bits w × (Bits n × Bits w)) : Bits (n+1) × Bits w :=
  let s := (ripple false (p.2.2.2,p.2.2.2,p.1)).1
  let a := ripple true (s,p.2.1,false)
  (put (!a.2) p.2.2.1, if a.2 then s else a.1)

def divide : {n : ℕ} → Bits n × Bits w → Bits n × Bits w
  | 0, _ => ((),blank w)
  | _+1, p => divFinish (low p.1,p.2,divide (high p.1,p.2))

private theorem divFinish_spec (b : Bool) (d : Bits w) (p : Bits n × Bits w)
    (hr : value p.2 < value d) (hb : b.toNat + 2*value p.2 < 2^w) :
    let q := divFinish (b,d,p)
    value q.2 + value d * value q.1 =
      b.toNat + 2 * (value p.2 + value d * value p.1) ∧ value q.2 < value d := by
  let s := (ripple false (p.2,p.2,b)).1
  have hbit := bit_le b
  have hs : value s = value p.2 + value p.2 + b.toNat := add_fit (by omega)
  change value (if (ripple true (s,d,false)).2 then s else (ripple true (s,d,false)).1)
    + value d * value (put (!(ripple true (s,d,false)).2) p.1) = _ ∧
    value (if (ripple true (s,d,false)).2 then s else (ripple true (s,d,false)).1) < _
  rw [value_put,Nat.mul_add,Nat.mul_left_comm (value d) 2]
  by_cases h : value s < value d
  · rw [(borrow _ _).mpr h]
    simp only [if_true,Bool.not_true,Bool.toNat_false,Nat.mul_zero]
    omega
  · have ha : (ripple true (s,d,false)).2 = false := by
      simpa only [Bool.not_eq_true] using (borrow _ _).not.mpr h
    have he := sub_fit (Nat.le_of_not_lt h)
    simp only [ha,Bool.false_eq_true,if_false,Bool.not_false,Bool.toNat_true,Nat.mul_one]
    omega

private theorem divide_spec (x : Bits n) (d : Bits w) (hd : 0 < value d) (h : value x < 2^w) :
    let p := divide (x,d)
    value p.2 + value d * value p.1 = value x ∧ value p.2 < value d := by
  induction n with
  | zero => simpa [divide,value]
  | succ n ih =>
    rw [value_succ x] at h ⊢
    obtain ⟨he,hr⟩ := ih (high x) (by omega)
    rw [divide, ← he]
    exact divFinish_spec (low x) d (divide (high x,d)) hr (by omega)

theorem divide_value (x d : Bits w) (hd : 0 < value d) :
    value x / value d = value (divide (x,d)).1 ∧
    value x % value d = value (divide (x,d)).2 :=
  (Nat.div_mod_unique hd).mpr (divide_spec x d hd (value_lt x))

end BoundedRank.Binary
