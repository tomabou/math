import FastLDMI.Blocking.Pipe.Scalar.ChooseBase

/-! Select one of finitely many hit budgets, and the corresponding two multiplication kernels. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open OAI.LinearAlgebra.MatrixExponent Finset
noncomputable section
namespace Curve

variable {K : Type} [Field K] [DecidableEq K] {r j m n p k : ℕ}

structure Schedule where
  point : Shape
  base : ℕ
  seeds : PairSeed

def choose (u : 0 < r) (m : Menu r) (n G : ℕ) :=
  let b := coarse (12*r) n n
  let t := MM.Bank.repeated b.value 4
  let j := MM.Bank.seek (3*r) G 1 t.value
  let x := Schedule.mk (atLevel u j.value) b.value (m j.value)
  MM.Result.mk x (1+3+b.cost+2+t.cost+1+4+j.cost+1+1+3+1)

theorem choose_cost (u : 0 < r) (m : Menu r) (n G : ℕ) :
    (choose u m n G).cost ≤ (n+1)*(110*r+100) := by
  have z := MM.Bank.seek_cost (3*r) G 1 ((coarse (12*r) n n).value^4)
  simp only [choose,coarse_time,MM.Bank.repeated_eq,Nat.add_mul,one_mul]
  nlinarith only [z,Nat.zero_le n,Nat.zero_le r,Nat.zero_le (n*r)]

structure Rounded (n G r C : ℕ) (x : Schedule) : Prop where
  precision : x.point.granularity = r
  tools : ValidPair x.point x.seeds C
  basePos : 0 < x.base
  lower : n ≤ x.base ^ x.point.full
  upper : x.base ^ x.point.full ≤ 2^(12*r)*n
  hits : G ≤ x.base ^ x.point.hits
  close : x.base ^ x.point.hits ≤ x.base^4 * G

theorem choose_spec {G C : ℕ} {u : 0 < r} {m : Menu r}
    (v : ValidMenu u m C) (h : 0 < G) (k : G ≤ n) : Rounded n G r C (choose u m n G).value := by
  let b := (coarse (12*r) n n).value
  obtain ⟨bp,bn,bh⟩ := coarse_final (show 0 < 12*r by omega) (h.trans_le k)
  have a : G ≤ 1*(b^4)^(3*r) := by
    rw [one_mul,← pow_mul,show 4*(3*r)=12*r by omega]
    exact k.trans bn
  let i := (MM.Bank.seek (3*r) G 1 (b^4)).value
  have d := MM.Bank.seek_spec (3*r) G 1 (b^4) a
  simp only [choose,MM.Bank.repeated_eq]
  refine ⟨rfl,v i,bp,bn,bh,?_,?_⟩
  · change G ≤ b^(4*i.val)
    rw [pow_mul]
    exact (by simpa only [one_mul] using d.1)
  change b^(4*i.val) ≤ b^4*G
  rw [pow_mul]
  by_cases e : i.val = 0
  · rw [e,pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (by unfold b;positivity)
  have g : (b^4)^(i.val-1) < G := by
    simpa only [one_mul] using d.2 (show 0 < i.val by omega)
  conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr e),pow_succ']
  exact Nat.mul_le_mul_left _ g.le

end Curve

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
