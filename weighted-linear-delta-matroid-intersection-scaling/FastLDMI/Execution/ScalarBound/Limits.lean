import FastLDMI.Audit.DigitSteps.Code

/-! # Ranges of both operands, the result and every table address -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

/-- Small scalars in the signed scaling language. The parameters on an
operation are the actual operands recorded by the interpreter. -/
def small (b : Nat) (x : Int) := x.natAbs ≤ b

def binary (b : Nat) (x y z : Int) := small b x ∧ small b y ∧ small b z

/-- The size used by the digit arrays is exactly the number of labels.
A failed loop test occurs at that size. -/
def permits (m b : Nat) : Op → Prop
  | .literal j => j ≤ 256
  | .add x y => binary b x y (x+y)
  | .sub x y => binary b x y (x-y)
  | .mul x y => binary b x y (x*y)
  | .half x => small b x ∧ small b (x/2)
  | .lt x y | .le x y => small b x ∧ small b y
  | .reserve j | .seed j => j = m
  | .read j i => j = m ∧ i < m
  | .check i true | .address i | .store i | .increment i | .accumulate i _ _ => i < m
  | .check i false => i = m
  | _ => True

def clean (m b : Nat) (l : List Op) := ∀ o ∈ l, permits m b o

theorem append {l r : List Op} : clean m b (l ++ r) ↔ clean m b l ∧ clean m b r := by
  simp only [clean,List.mem_append,or_imp,forall_and]

theorem cons {o : Op} {l : List Op} :
    clean m b (o::l) ↔ permits m b o ∧ clean m b l := by
  simp [clean]

end FastLDMI.Scaling.ScalarBound

