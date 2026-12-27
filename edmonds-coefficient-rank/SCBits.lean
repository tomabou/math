import Mathlib.Data.Nat.Size

/-!
# A binary word and a ripple carry or borrow

Words are linked tuples of bits, least significant first. The only
observations of a nonempty word are its head bit and its tail. The maps
`value` and `fromNat` specify the meaning and the input encoding. They are
absent from the compiled programs.
-/

set_option autoImplicit false
namespace BoundedRank.Binary

def Bits : ℕ → Type
  | 0 => Unit
  | w+1 => Bool × Bits w

variable {w : ℕ}

def low (x : Bits (w+1)) : Bool := x.1
def high (x : Bits (w+1)) : Bits w := x.2
def put (b : Bool) (x : Bits w) : Bits (w+1) := (b,x)

def value : {w : ℕ} → Bits w → ℕ
  | 0, _ => 0
  | _+1, x => (low x).toNat + 2 * value (high x)

@[simp] theorem value_put (b : Bool) (x : Bits w) :
    value (put b x) = b.toNat + 2 * value x := rfl

theorem value_succ (x : Bits (w+1)) :
    value x = (low x).toNat + 2 * value (high x) := rfl

theorem bit_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem value_lt (x : Bits w) : value x < 2^w := by
  induction w with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [value_succ,pow_succ]
    have := ih (high x)
    have := bit_le (low x)
    omega

def fromNat : (w : ℕ) → ℕ → Bits w
  | 0, _ => ()
  | w+1, n => put (decide (n%2 = 1)) (fromNat w (n/2))

theorem value_fromNat {n : ℕ} (h : n < 2^w) : value (fromNat w n) = n := by
  induction w generalizing n with
  | zero =>
    change 0 = n
    simp at h
    omega
  | succ w ih =>
    rw [pow_succ] at h
    rw [fromNat,value_put,ih (by omega)]
    by_cases e : n%2 = 1 <;> simp [e] <;> omega

def blank : (w : ℕ) → Bits w
  | 0 => ()
  | w+1 => put false (blank w)

@[simp] theorem value_blank (w : ℕ) : value (blank w) = 0 := by
  induction w with
  | zero => rfl
  | succ n ih => simp [blank,ih]

def test : {w : ℕ} → Bits w → Bool
  | 0, _ => true
  | _+1, x => !low x && test (high x)

theorem test_iff (x : Bits w) : test x = true ↔ value x = 0 := by
  induction w with
  | zero => simp [test,value]
  | succ n ih =>
    rw [test,value_succ]
    cases h : low x <;> simp [ih]
    omega

/-- Both full adders and full subtractors have the same output bit. -/
def digit (x y c : Bool) : Bool := (x ^^ y) ^^ c

def carry (sub x y c : Bool) : Bool :=
  let u := if sub then !x else x
  (u && y) || (u && c) || (y && c)

private theorem digit_add (x y c : Bool) :
    (digit x y c).toNat + 2 * (carry false x y c).toNat =
      x.toNat + y.toNat + c.toNat := by
  cases x <;> cases y <;> cases c <;> decide

private theorem digit_sub (x y c : Bool) :
    (digit x y c).toNat + y.toNat + c.toNat =
      x.toNat + 2 * (carry true x y c).toNat := by
  cases x <;> cases y <;> cases c <;> decide

abbrev RippleInput (w : ℕ) := Bits w × Bits w × Bool

def ripple (sub : Bool) : {w : ℕ} → RippleInput w → Bits w × Bool
  | 0, p => ((),p.2.2)
  | _+1, p =>
    let x := low p.1
    let y := low p.2.1
    let c := p.2.2
    let r := ripple sub (high p.1,high p.2.1,carry sub x y c)
    (put (digit x y c) r.1,r.2)

theorem ripple_add (x y : Bits w) (c : Bool) :
    value (ripple false (x,y,c)).1 + 2^w * (ripple false (x,y,c)).2.toNat =
      value x + value y + c.toNat := by
  induction w generalizing c with
  | zero => simp [ripple,value]
  | succ n ih =>
    have lo := digit_add (low x) (low y) c
    have hi := ih (high x) (high y) (carry false (low x) (low y) c)
    rw [value_succ x,value_succ y,ripple,value_put,pow_succ,Nat.mul_right_comm (2^n) 2]
    dsimp only
    omega

theorem ripple_sub (x y : Bits w) (c : Bool) :
    value (ripple true (x,y,c)).1 + value y + c.toNat =
      value x + 2^w * (ripple true (x,y,c)).2.toNat := by
  induction w generalizing c with
  | zero => simp [ripple,value]
  | succ n ih =>
    have lo := digit_sub (low x) (low y) c
    have hi := ih (high x) (high y) (carry true (low x) (low y) c)
    rw [value_succ x,value_succ y,ripple,value_put,pow_succ,Nat.mul_right_comm (2^n) 2]
    dsimp only
    omega

theorem add_fit {x y : Bits w} {c : Bool} (h : value x + value y + c.toNat < 2^w) :
    value (ripple false (x,y,c)).1 = value x + value y + c.toNat := by
  have e := ripple_add x y c
  cases hc : (ripple false (x,y,c)).2 <;> simp [hc] at e <;> omega

theorem borrow (x y : Bits w) :
    (ripple true (x,y,false)).2 = true ↔ value x < value y := by
  have e := ripple_sub x y false
  have hr := value_lt (ripple true (x,y,false)).1
  cases hc : (ripple true (x,y,false)).2 <;> simp [hc] at e ⊢ <;> omega

theorem sub_fit {x y : Bits w} (h : value y ≤ value x) :
    value (ripple true (x,y,false)).1 + value y = value x := by
  have e := ripple_sub x y false
  have hc : (ripple true (x,y,false)).2 = false := by
    simpa only [Bool.not_eq_true] using (borrow x y).not.mpr h.not_gt
  simpa only [hc,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] using e

end BoundedRank.Binary
