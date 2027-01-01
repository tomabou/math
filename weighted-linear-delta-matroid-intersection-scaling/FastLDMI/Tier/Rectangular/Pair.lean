import FastLDMI.Pulse.Matrix
import FastLDMI.Frontier.Rank

/-! # In-place additive skew updates -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier.Rectangular
open Polar Polar.Frontier Pulse
noncomputable section
variable {I K : Type} [DecidableEq I] [Field K]
    {A B : Matrix I I K} {s t : List I} {r z : I → K}
    {h i j x y : I} {d : K} {a : Axis I} {m n : ℕ}


def write (A : Matrix I I K) (i j : I) (d : K) := do
  let a ← read A i
  let b ← Pulse.put a j d
  let c ← Pulse.put A i b
  ref (Matrix.of c)

def bump (A : Matrix I I K) (i j : I) (d : K) := do
  let b ← cell A i j
  let c ← fadd b d
  write A i j c

def paint (A : Matrix I I K) (i j : I) (d : K) := do
  let B ← bump A i j d
  let m ← fneg d
  bump B j i m

omit [Field K] in
theorem write_val (A : Matrix I I K) (i j : I) (d : K) (x y : I) :
    (write A i j d).val x y = if x = i ∧ y = j then d else A x y := by
  by_cases p : x = i <;> by_cases q : y = j <;>
    simp [write,Pulse.read,Pulse.put,p,q]

theorem bump_val (A : Matrix I I K) (i j : I) (d : K) (x y : I) :
    (bump A i j d).val x y = A x y + if x = i ∧ y = j then d else 0 := by
  simp only [bump,bind_val,write_val,cell_val,fadd]
  split
  · rename_i e; rw [e.1,e.2]
  rw [add_zero]

theorem paint_val (A : Matrix I I K) (i j : I) (d : K) (x y : I) :
    (paint A i j d).val x y = A x y +
      (if x = i ∧ y = j then d else 0) - if y = i ∧ x = j then d else 0 := by
  simp only [paint,bind_val,bump_val,fneg,and_comm (a:=x = j)]
  by_cases e : y = i ∧ x = j <;> simp only [e,if_true,if_false,and_self,sub_eq_add_neg,neg_zero]

theorem paint_time (A : Matrix I I K) (i j : I) (d : K) :
    (paint A i j d).time = 58 := by rfl

end
end FastLDMI.Tier.Rectangular
