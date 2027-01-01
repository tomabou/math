import FastLDMI.Execution.Control.Products

/-! Optional scalar implementation of an index quotient and remainder. It doubles the divisor on descent and tests the next digit on return. Divisor zero follows Lean's total convention. -/

namespace FastLDMI.Steps.Arithmetic
open MM
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x : ℕ}

namespace Index
def guard (x d : ℕ) : Sheet :=
  [(.compare,[0,d]),(.compare,[d,x]),(.arithmetic,[]),(.branch,[])]

def stop (x d : ℕ) : Calc (ℕ × ℕ) :=
  ⟨(0,x),guard x d ++ [(.literal,[0]),(.store,[0]),(.store,[x]),(.jump,[])]⟩

def digit (d q r : ℕ) : Calc (ℕ × ℕ) :=
  let p := q+q
  let start : Sheet := [(.load,[q]),(.load,[r]),(.arithmetic,[q,q,p]),(.compare,[r,d]),(.branch,[])]
  if r < d then
    ⟨(p,r),start ++ [(.store,[p]),(.store,[r]),(.jump,[])]⟩
  else
    ⟨(p+1,r-d),start ++ [(.arithmetic,[p,1,p+1]),(.arithmetic,[r,d,r-d]),
      (.store,[p+1]),(.store,[r-d]),(.jump,[])]⟩

def descend (x d : ℕ) : Sheet :=
  guard x d ++ [(.arithmetic,[d,d,d+d]),(.load,[x]),(.load,[d+d]),
    (.store,[x]),(.store,[d+d]),(.jump,[])]

def combine (x d : ℕ) (z : Calc (ℕ × ℕ)) : Calc (ℕ × ℕ) :=
  let y := digit d z.value.1 z.value.2
  ⟨y.value,descend x d ++ z.record ++ y.record⟩

def divide (x d : ℕ) : Calc (ℕ × ℕ) :=
  if _h : 0 < d ∧ d ≤ x then combine x d (divide x (d+d)) else stop x d
termination_by x+1-d
decreasing_by omega

theorem digit_cost (d q r : ℕ) : (digit d q r).record.length ≤ 10 := by
  unfold digit
  split <;> simp

theorem combine_cost (x d : ℕ) (z : Calc (ℕ × ℕ)) :
    (combine x d z).record.length ≤ z.record.length + 20 := by
  have a := digit_cost d z.value.1 z.value.2
  simp only [combine,List.length_append,show (descend x d).length = 10 by rfl]
  omega

end Index

end FastLDMI.Steps.Arithmetic
