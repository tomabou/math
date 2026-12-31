import Rank2.OnlineExtension.Root

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExtension.Span
open Online
open UniformDense (Post)
variable {d m n p e q a b c i j k u v r w N : ℕ}
variable {K : Type} [Field K] {x y z : K} {B : List (K × K)}

/-- Scalar arithmetic here runs only after detection of a positive
characteristic. Its height gauge is zero. Each nontrivial iteration
pays for a halving, a parity test, two products and the stack frame. -/
def power (x : K) (p : ℕ) : Run K :=
  if h : p < 2 then
    .step (if p = 0 then 1 else x) 12
  else
    let y := power x (p/2)
    let t := y.val*y.val
    ⟨if p%2 = 0 then t else t*x, y.work+32, y.peak⟩
termination_by p
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem power_ok (x : K) (p : ℕ) :
    Post (power x p) (32*limit p) 0 (fun y => y = x^p) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rw [power]
    split
    · have hl := Nat.log_of_lt (b:=2) (n:=p) (by assumption)
      rcases (show p=0 ∨ p=1 by omega) with he|he
      all_goals subst p;constructor <;> simp [Run.step,limit]
    · rename_i hp
      have hu := ih (p/2) (Nat.div_lt_self (by omega) (by decide))
      refine ⟨?_,?_,hu.peak⟩
      · dsimp only
        rw [hu.val,←pow_add]
        split
        · exact congrArg (x^·) (by omega)
        · rw [←pow_succ];exact congrArg (x^·) (by omega)
      have h := hu.work
      dsimp only
      unfold limit at *
      rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (not_lt.mp hp)]
      omega

/-- Evaluate each saved linearized factor once, from oldest to newest. -/
def test (p : ℕ) (x : K) : List (K × K) → Run K
  | [] => .step x 8
  | (_,t)::l =>
    let r := test p x l
    let a := r.val/t
    let y := power a p
    ⟨y.val-a,r.work+y.work+32,max r.peak y.peak⟩

theorem test_ok (p : ℕ) (x : K) (B : List (K × K)) :
    Post (test p x B) (8+B.length*(32*limit p+32)) 0 (fun y => y = eval p B x) := by
  induction B with
  | nil => exact ⟨rfl,by simp [test,Run.step],le_rfl⟩
  | cons a l ih =>
    obtain ⟨b,t⟩ := a
    have hu := power_ok ((test p x l).val/t) p
    refine ⟨?_,?_,max_le ih.peak hu.peak⟩
    · simp only [test,eval]
      rw [hu.val,ih.val]
    simp only [test,List.length_cons,Nat.succ_mul l.length]
    have hx := ih.work
    have hy := hu.work
    omega

theorem test_cost (hp : p < d) (hl : B.length ≤ limit d) :
    (test p x B).work ≤ 80*limit d^2 := by
  refine (test_ok p x B).work.trans ?_
  have h : 1 ≤ limit d := by unfold limit;omega
  have hu := limit_mono hp.le
  have ht := Nat.mul_le_mul hl (show 32*limit p+32 ≤ 64*limit d by omega)
  nlinarith [Nat.pow_le_pow_right h (show 1 ≤ 2 by decide)]

end Rank2.OnlineExtension.Span
