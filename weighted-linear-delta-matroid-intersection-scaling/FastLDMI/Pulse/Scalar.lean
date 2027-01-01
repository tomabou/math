import FastLDMI.Pulse.Index

/-! # Individual operations on integral prices and counters

The integer sort uses arithmetic division by two, as in the LDMI scalar
interface. Converting a nonnegative integer between a counter and a
price changes its type tag. No conversion between either sort and the
field is provided. The input read and one result slot are charged.
-/
namespace FastLDMI.Pulse

inductive Unary : Type → Type → Type where
  | halve : Unary ℤ ℤ
  | ofNat : Unary ℕ ℤ
  | absolute : Unary ℤ ℕ

def Unary.apply : {I J : Type} → Unary I J → I → J
  | _,_,.halve,x => x / 2
  | _,_,.ofNat,x => (x : ℤ)
  | _,_,.absolute,x => x.natAbs

def scalar {I J : Type} (op : Unary I J) (x : I) := do
  let u ← ref x
  ref (op.apply u)

def toNat (x : ℤ) := do
  let b ← intLT x 0
  test b (fun _ => ref 0) (fun _ => scalar .absolute x)

theorem toNat_val (x : ℤ) : (toNat x).val = x.toNat := by
  simp only [toNat,bind_val,intLT,test_val,ref_val,decide_eq_true_eq,scalar,Unary.apply]
  split <;> omega

theorem toNat_le (x : ℤ) : (toNat x).time ≤ 9 := by
  simp only [toNat,bind_time,intLT,test_time,ref_time,scalar]
  split <;> decide

def parity (x : ℤ) := do
  let y ← scalar .halve x
  let z ← intAdd y y
  let r ← intSub x z
  intEq r 1

theorem parity_val (x : ℤ) : (parity x).val = decide (x % 2 = 1) := by
  simp only [parity,scalar,bind_val,ref_val,Unary.apply,intAdd,intSub,intEq,decide_eq_decide]
  omega

theorem parity_time (x : ℤ) : (parity x).time = 15 := rfl

def odd (x : ℕ) := do
  let z ← scalar .ofNat x
  parity z

theorem odd_val (x : ℕ) : (odd x).val = decide (x % 2 = 1) := by
  simp only [odd,bind_val,parity_val,scalar,ref_val,Unary.apply,decide_eq_decide]
  omega

theorem odd_time (x : ℕ) : (odd x).time = 19 := rfl

end FastLDMI.Pulse
