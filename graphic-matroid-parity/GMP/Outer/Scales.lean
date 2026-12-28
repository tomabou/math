import GMP.Outer.Bisect

/-!
# The number of short layers and the packed-test logarithm

The integer square root uses the bisection routine. The second loop
computes the ceiling logarithm by doubling only up to the first power
of two at least twice the vertex count.
-/

namespace GMP.Outer

open GMP.Cost GMP.Reduction.ArrayCode

def squareFits (n x : ℕ) : Run Bool :=
  Cost.bind (Cost.mul x x) fun s => Cost.le s n

def count (n : ℕ) :=
  Cost.bind (bisect n (squareFits n)) fun root =>
  Cost.bind (Cost.sub root 1) fun k =>
  Cost.bind (Cost.div k 2) ret

def doubleStep (top : ℕ) (_ : ℕ) (s : ℕ × ℕ) :=
  branch (Cost.le top s.1)
    (fun _ => ret (s,true))
    (fun _ =>
      Cost.bind (Cost.mul 2 s.1) fun x =>
      Cost.bind (Cost.add s.2 1) fun y => ret ((x,y),false))

def bits (n : ℕ) :=
  Cost.bind (Cost.mul 2 n) fun top =>
  Cost.bind (repeatUntil top (doubleStep top) (1,0)) fun s => ret s.2

theorem width_le (n : ℕ) : Time.width n ≤ n := by
  rw [Time.width,Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    by_cases h : n = 0
    · subst n
      decide
    omega

theorem bisection_width (n : ℕ) : Nat.clog 2 (n+1) ≤ Time.width n := by
  by_cases h : n = 0
  · subst n
    decide
  exact Nat.clog_monotone _ (by omega : n+1 ≤ 2*n)

theorem count_spec (n : ℕ) :
    (count n).1 = Driver.layerCount n ∧ (count n).2 ≤ 16+13*Time.width n := by
  have ok (x : ℕ) : (squareFits n x).1 = true ↔ x ≤ Nat.sqrt n :=
    decide_eq_true_iff.trans Nat.le_sqrt.symm
  obtain ⟨out,cost⟩ := bisect_spec (Nat.sqrt_le_self n) ok (c := 3) (fun _ => le_rfl)
  simp only [count,Cost.bind,out,Cost.sub,Cost.div,ret]
  exact ⟨rfl,by have := bisection_width n; omega⟩

theorem double_enough (top i x y : ℕ) (h : top ≤ x) :
    doubleStep top i (x,y) = (((x,y),true),2) := by
  simp [doubleStep,Cost.le,ret,branch,h]

theorem double_again (top i x y : ℕ) (h : x < top) :
    doubleStep top i (x,y) = (((2*x,y+1),false),6) := by
  simp [doubleStep,Cost.le,ret,branch,h.not_ge,Cost.bind,Cost.mul,Cost.add]

theorem double_from (top fuel i r : ℕ) (hr : r ≤ Nat.clog 2 top)
    (steps : Nat.clog 2 top ≤ r+fuel) :
    let z := untilFrom (doubleStep top) fuel i (2^r,r)
    z.1.2 = Nat.clog 2 top ∧ z.2 ≤ 4+9*(Nat.clog 2 top - r) := by
  induction fuel generalizing r i with
  | zero =>
    rw [untilFrom]
    exact ⟨show r = Nat.clog 2 top by omega,by omega⟩
  | succ fuel ih =>
    rw [untilFrom]
    rcases hr.eq_or_lt with eq|lt
    · rw [double_enough _ _ _ _ ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp eq.ge)]
      exact ⟨eq,by simp⟩
    rw [double_again _ _ _ _ (Nat.pow_lt_of_lt_clog lt),← pow_succ']
    obtain ⟨out,time⟩ := ih (i+1) (r+1) lt (by omega)
    simp only [Bool.false_eq_true,ite_false]
    exact ⟨out,by omega⟩

theorem bits_spec (n : ℕ) :
    (bits n).1 = Time.width n ∧ (bits n).2 ≤ 7+9*Time.width n := by
  have enough : Nat.clog 2 (2*n) ≤ 0+2*n :=
    (width_le n).trans (by omega)
  obtain ⟨out,cost⟩ := double_from (2*n) (2*n) 0 0 (Nat.zero_le _) enough
  rw [pow_zero] at out cost
  simp only [bits,Cost.bind,Cost.mul,repeatUntil,ret,Time.width]
  exact ⟨out,by omega⟩

section Syntax

variable {F E : Type} [Field F] [DecidableEq F]

theorem checkedCount {n : E → ℕ} (hn : View F n) :
    Checked F (fun z => keep z (count (n z))) := by
  have test : ReadFlag F (fun z => squareFits (n z)) := by
    unfold ReadFlag squareFits
    apply letExpr
    · exact .idx .mul (.snd .arg) (.snd .arg)
    exact .idx .le (.snd .arg) (.comp (.fst (.fst .arg)) hn)
  have run := checkedBisect hn test
  have finish : Checked F (fun z : E × ℕ => keep z.1
      (Cost.bind (Cost.sub z.2 1) fun k => Cost.bind (Cost.div k 2) ret)) := by
    apply letKeep
    · exact .idx .sub (.snd .arg) (.lit .index 1)
    apply letKeep
    · exact .idx .div (.snd .arg) (.lit .index 2)
    exact .value (.split (.comp .fst .fst) .arg)
  exact Checked.pipe run finish

theorem checkedDouble {top : E → ℕ} (h : View F top) :
    Checked F (fun z : ℕ × E × Interval =>
      Greedy.carried z.2.1 (doubleStep (top z.2.1) z.1 z.2.2)) := by
  apply exposeFlag
  unfold doubleStep
  apply branchKeep
  · exact .idx .le (.comp (.fst (.snd .arg)) h) (.fst (.snd (.snd .arg)))
  · exact .value (by certify_cost)
  apply letKeep
  · certify_cost
  apply letKeep
  · certify_cost
  exact .value (by certify_cost)

theorem checkedBits {n : E → ℕ} (hn : View F n) :
    Checked F (fun z => keep z (bits (n z))) := by
  unfold bits
  apply letKeep
  · exact .idx .mul (.lit .index 2) hn
  have sweep := Greedy.checkedUntil (bound := fun z : E × ℕ => z.2)
    (body := fun i (z : E × ℕ) => doubleStep z.2 i) (.snd .arg)
    (checkedDouble (F := F) (top := fun z : E × ℕ => z.2) (.snd .arg))
  have m : Move F (fun z : E × ℕ => (z,(1,0))) :=
    .save scalarEdge (.lit scalarEdge (1,0))
  exact Checked.input m (Checked.pipe sweep (.value (.split .fst .snd)))

end Syntax
end GMP.Outer
