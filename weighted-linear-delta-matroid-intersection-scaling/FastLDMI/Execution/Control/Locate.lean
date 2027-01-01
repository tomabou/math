import FastLDMI.Execution.Control.Seek
import FastLDMI.Execution.Control.Transfer

/-! Shared finite-grid search. The two variable inputs are the rounded base and a target count. The exponent and number of levels per precision unit are fixed. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Tree
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

open Control

def locate (x d a r G : ℕ) : Calc (Fin (a*r+1)) :=
  let t := powerRun x d
  let j := seekRun (a*r) (8*G) 1 t.value
  ⟨j.value,transfer [x,d] ++ t.record ++ [(.arithmetic,[a,r,a*r]),(.arithmetic,[8,G,8*G])] ++
    transfer [a*r,8*G,1,t.value] ++ j.record ++ [(.fetch,[j.value.val])]⟩

theorem locate_value (x d a r G : ℕ) :
    (locate x d a r G).value = (Bank.seek (a*r) (8*G) 1 (Bank.repeated x d).value).value := by
  simp only [locate,(seek_agrees _ _ _ _).1,(power_agrees _ _).1]

theorem locate_cost (x d a r G : ℕ) :
    (locate x d a r G).record.length =
      callWith 2+(Bank.repeated x d).cost+2*arith1+callWith 4+
      (Bank.seek (a*r) (8*G) 1 (Bank.repeated x d).value).cost+fetch1 := by
  simp only [locate,List.length_append,List.length_cons,List.length_nil,transfer_cost,
    (power_agrees _ _).1,(power_agrees _ _).2,(seek_agrees _ _ _ _).2]
  rfl

theorem locate_within (p : 0 < r) (h : 0 < a) (s : 0 < d) (f : 0 < x)
    (l : d*(a*r) ≤ D) (m : D ≤ b) (z : x^D ≤ b) (t : 8 ≤ b) (g : 8*G ≤ b) :
    Within b (locate x d a r G).record := by
  have ar := Nat.mul_pos h p
  have e := (Nat.le_mul_of_pos_right d ar).trans l
  have j := (Nat.le_mul_of_pos_left (a*r) s).trans (l.trans m)
  have q := Nat.le_mul_of_pos_right a p
  have y := Nat.le_mul_of_pos_left r h
  have v := (Nat.le_self_pow (by omega : D ≠ 0) _).trans z
  have w : 0 < (powerRun x d).value := by rw [power_value];positivity
  have u : (powerRun x d).value ≤ b := by
    rw [power_value];exact (Nat.pow_le_pow_right f e).trans z
  have k : 1*(powerRun x d).value^(a*r) ≤ b := by
    rw [power_value,one_mul,← pow_mul];exact (Nat.pow_le_pow_right f l).trans z
  have rj := (seekRun (a*r) (8*G) 1 (powerRun x d).value).value.isLt
  simp only [locate,within_join]
  refine ⟨⟨⟨⟨⟨transfer_bound ?_,power_within f le_rfl e m z⟩,?_⟩,transfer_bound ?_⟩,
    seek_within w j g u k⟩,?_⟩
  all_goals simp [Within];omega

end FastLDMI.Steps.Arithmetic
