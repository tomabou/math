import FastLDMI.Execution.Control.Candidates

/-! Each of the four branches compares scalar counts. The only scaled count is four times the cardinality of a vertex mask. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}
namespace Safe
variable {F : A → HeapTree t m} {U : A → Mask t} {V : A → Fin m}
  {p : Prog F} {q : Prog U} {w : Prog V} {x : A}

theorem rule (u : Safe b p x) (a : Safe b q x) (s : 4*m ≤ b) (r : t ≤ b) (h : 4 ≤ b) :
    Safe b (p.rule q) x := by
  have m₁ : m ≤ b := by omega
  have z : 0 < b := by omega
  have cv := u.verts.card m₁ z
  have eq := (u.equal a m₁ r (by omega)).card m₁ z
  have y : (F x).verts.card ≤ b := (count_le _).trans m₁
  have j : ((F x).equal (U x)).card ≤ b := (count_le _).trans m₁
  have v := (Safe.low (h:=by decide) h).times cv h y ((Nat.mul_le_mul_left 4 (count_le _)).trans s)
  have e := (Safe.low (h:=by decide) h).times eq h j ((Nat.mul_le_mul_left 4 (count_le _)).trans s)
  apply Safe.branch (cv.natEq (Safe.low (by omega)) y (by omega)) (fun _ => tag)
  intro _
  apply Safe.branch
    (v.le (a.card r z) ((Nat.mul_le_mul_left 4 (count_le _)).trans s) ((count_le _).trans r))
    (fun _ => tag)
  exact fun _ => Safe.branch (cv.le e y ((Nat.mul_le_mul_left 4 (count_le _)).trans s))
    (fun _ => tag) (fun _ => tag)

theorem score {j : A → Rule} {l : Prog j} (u : Safe b p x) (a : Safe b q x)
    (d : Safe b l x) (v : Safe b w x) (s : m ≤ b) (r : t ≤ b) (h : 0 < b) :
    Safe b (p.score q l w) x := by
  apply Safe.branch (d.ruleEq tag)
  · exact fun _ => (u.number a v s r h).minus (u.degree v s h)
      ((number_le _ _ _).trans r) ((degree_le _ _).trans s)
  exact fun _ => Safe.low h

theorem score_le (z : HeapTree t m) (l : Mask t) (j : Rule) (i : Fin m) :
    z.score l j i ≤ t+1 := by
  unfold Tree.score Tree.excess
  have := number_le z l i
  split <;> omega

end Safe
end FastLDMI.Steps.Arithmetic
