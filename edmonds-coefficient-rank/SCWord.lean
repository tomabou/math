import SCNat
import SCRational

/-!
# Word gcd and signed arithmetic

The Euclidean loop has a fixed number of steps. Its correctness follows by
projecting each step to the two mathematical values and applying the
two-step halving bound. A signed word may represent zero with either sign.
-/

set_option autoImplicit false
namespace BoundedRank.Binary

variable {w : ℕ}

def gStep (p : Bits w × Bits w) : Bits w × Bits w :=
  if test p.1 then p else ((divide (p.2,p.1)).2,p.1)

def gcdWord (p : Bits w × Bits w) : Bits w := ((gStep^[2*w]) p).2

theorem value_gcdWord (x y : Bits w) : value (gcdWord (x,y)) = Nat.gcd (value x) (value y) := by
  let v := fun p : Bits w × Bits w => (value p.1,value p.2)
  have sc : Function.Semiconj v gStep Rational.step := by
    intro p
    by_cases h : value p.1 = 0
    · simp [v,gStep,Rational.step,test_iff,h]
    · simp [v,gStep,Rational.step,test_iff,h,(divide_value p.2 p.1 (Nat.pos_of_ne_zero h)).2]
  have e := sc.iterate_right (2*w) (x,y)
  rw [Rational.gcd_bound w _ (Nat.size_le.mpr (value_lt x))] at e
  exact congrArg Prod.snd e

abbrev Signed (w : ℕ) := Bool × Bits w

def signed (x : Signed w) : ℤ :=
  if x.1 then -(value x.2 : ℤ) else (value x.2 : ℤ)

@[simp] theorem natAbs_signed (x : Signed w) : (signed x).natAbs = value x.2 := by
  unfold signed
  split <;> simp

def negate (x : Signed w) : Signed w := (!x.1,x.2)

@[simp] theorem signed_negate (x : Signed w) : signed (negate x) = -signed x := by
  cases h : x.1 <;> simp [signed,negate,h]

def product (p : Signed w × Signed w) : Signed w :=
  (p.1.1 ^^ p.2.1,times (p.1.2,p.2.2))

theorem signed_product {x y : Signed w} (h : (signed x * signed y).natAbs < 2^w) :
    signed (product (x,y)) = signed x * signed y := by
  rw [Int.natAbs_mul,natAbs_signed,natAbs_signed] at h
  cases hx : x.1 <;> cases hy : y.1 <;>
    simp [signed,product,hx,hy,times_fit h]

def plus (p : Signed w × Signed w) : Signed w :=
  let x := p.1
  let y := p.2
  if x.1 ^^ y.1 then
    let r := ripple true (x.2,y.2,false)
    if r.2 then (y.1,(ripple true (y.2,x.2,false)).1) else (x.1,r.1)
  else (x.1,(ripple false (x.2,y.2,false)).1)

theorem signed_plus {x y : Signed w} (h : (signed x).natAbs + (signed y).natAbs < 2^w) :
    signed (plus (x,y)) = signed x + signed y := by
  rw [natAbs_signed,natAbs_signed] at h
  have add := add_fit (x := x.2) (y := y.2) (c := false) (by simpa using h)
  have hzero := Bool.toNat_false
  by_cases lt : value x.2 < value y.2
  · have sub := sub_fit lt.le
    cases hx : x.1 <;> cases hy : y.1 <;>
      simp [signed,plus,hx,hy,(borrow _ _).mpr lt] <;> omega
  · have sub := sub_fit (Nat.le_of_not_lt lt)
    cases hx : x.1 <;> cases hy : y.1 <;>
      simp [signed,plus,hx,hy,(borrow _ _).not.mpr lt] <;> omega

def quotient (p : Signed w × Bits w) : Signed w :=
  (p.1.1,(divide (p.1.2,p.2)).1)

theorem value_quotient {x : Signed w} {d : Bits w} (hd : 0 < value d) :
    value (quotient (x,d)).2 = value x.2 / value d :=
  (divide_value _ _ hd).1.symm

theorem signed_quotient {x : Signed w} {d : Bits w} (hd : 0 < value d)
    (h : value d ∣ value x.2) :
    signed x = (value d : ℤ) * signed (quotient (x,d)) := by
  have he := Nat.mul_div_cancel' h
  cases hx : x.1 <;>
    simp only [Bool.false_eq_true,if_false,if_true,mul_neg,signed,value_quotient hd,show (quotient (x,d)).1 = x.1 from rfl,hx,
      ← Int.natCast_mul,he]

end BoundedRank.Binary
