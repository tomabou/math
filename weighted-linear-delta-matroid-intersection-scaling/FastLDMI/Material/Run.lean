import FastLDMI.Material.Trace

/-! # Evaluating a timed tape with the P4 interval solver -/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

variable {T : Tape K n k}

namespace Tape
variable (T : Tape K n k)

def run (d : Bank) (H : ℕ) (A : Sq K n) : Result (Sq K n × Rect K k n) :=
  let x := T.stage A k le_rfl
  let e := tabulate (Bound.given n) fun i => (⟨i,1⟩ : Result (Fin n))
  let y := walk d H T.scheme T.hub x.value.2
  let z := cross d H T.scheme y.value e.value
  let b := plus x.value.1 z.value
  ⟨(b.value,y.value),1+x.cost+1+e.cost+4+y.cost+2+z.cost+2+b.cost+2⟩

structure Correct (A : Sq K n) (b : Sq K n × Rect K k n) : Prop where
  last : b.1 = T.answer A
  row : ∀ i, b.2 i = T.path A i.val i.isLt.le (T.hub i)

variable {T}

theorem charges (z : Regime d ε C H n u M) (v : T.scheme.Good H)
    (cap : k ≤ n) (A : Sq K n) :
    (walk d H T.scheme T.hub (T.source A)).cost +
      (1+loopCost n 1+4+2+crossCost d H T.scheme id+2+rowCost n n 11+2) ≤
      charge C ε n*n*(n*u+M*T.scheme.exceptions) := by
  have b := (ordered_solver z v cap T.hub (T.source A)).2
  have a := finish_extra z v cap
  have extra : 1+loopCost n 1+4+2+crossCost d H T.scheme id+2+rowCost n n 11+2 ≤
      finish d H T.scheme := by
    unfold finish
    omega
  have de : debit u M T.scheme ≤ n*u+M*T.scheme.exceptions :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ cap) _
  have main := b.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left ((Scaling.bits n+1)*blockRate C ε n) de) 4)
  let g := n*u+M*T.scheme.exceptions
  have total : (Scaling.bits n + 1) * blockRate C ε n * g + (1000+6*unit C ε n)*n*g ≤
        charge C ε n*n*g := by
    unfold charge blockRate
    ring_nf; omega
  dsimp only [g] at total
  omega

theorem run_spec (z : Regime d ε C H n u M) (v : T.scheme.Good H)
    (cap : k ≤ n) (A : Sq K n) :
    T.Correct A (T.run d H A).value ∧
    (T.run d H A).cost ≤ (charge C ε n+110)*n*(n*u+M*T.scheme.exceptions)+30*T.total := by
  have e := (ordered_solver z v cap T.hub (T.source A)).1
  simp only [run,final,tabulate_uniform,cross_eq z.bank.good v,plus_eq]
  refine ⟨⟨?_,exact_row e⟩,?_⟩
  · have t := exact_path e k le_rfl
    rw [current_last] at t
    exact t
  · have b := charges z v cap A
    have f := T.stage_le z.positive cap
    have t : n ≤ n*u+M*T.scheme.exceptions :=
      (Nat.le_mul_of_pos_right _ z.up).trans (Nat.le_add_right ..)
    have a : 100*n*n+1 ≤ 110*n*(n*u+M*T.scheme.exceptions) :=
      (show 100*n*n+1 ≤ 110*n*n by nlinarith [z.positive]).trans (Nat.mul_le_mul_left _ t)
    change 1+T.stageCost k le_rfl+1+loopCost n 1+4+
      (walk d H T.scheme T.hub (T.source A)).cost+2+
      crossCost d H T.scheme id+2+rowCost n n 11+2 ≤ _
    rw [Nat.add_mul (charge ..),Nat.add_mul]
    omega

end Tape
end
end FastLDMI.Material
