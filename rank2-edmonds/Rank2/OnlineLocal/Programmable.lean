import Rank2.OnlineLocal.Pool

/-! Only integer comparisons of dimensions are made before the
first charged operation. The same evaluator covers every shape. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Profile
open Online Local
variable {l C d m n p k i : ℕ} {v : Profile}

def multiplier (C : ℕ) := 1000000 + 512*C

theorem multiplier_large (C N : ℕ) : 67 ≤ multiplier C * limit N := by
  have h := large_limit N
  exact (show 67 ≤ multiplier C by unfold multiplier;omega).trans
    (Nat.le_mul_of_pos_right _ (by omega))

theorem ambient {x : ℕ} (h : m ≤ x) : price (7*m+1) ≤ 512*limit (x+1) := by
  have h₀ : limit (7*m+2) ≤ limit (2*(2*(2*(x+1)))) := limit_mono (by omega)
  have h₁ := double_limit (2*(2*(x+1)))
  have h₂ := double_limit (2*(x+1))
  have h₃ := double_limit (x+1)
  have h₄ := large_limit (x+1)
  change 128*limit (7*m+2) ≤ _
  omega

theorem bound (C n : ℕ) (h : admitted l d p m k) :
    let x := d+n+p+m+k
    Launch.priceCode m k (budget C x) (budget C x) ≤ multiplier C*limit (x+1) := by
  intro x
  have hx : m ≤ x := by unfold x;omega
  have hy : width k ≤ x := h.big.trans (by unfold x;omega)
  refine (fixed_fee h.1 (ambient hx) ((initial_toll hy).trans (by omega))).trans ?_
  have hz := large_limit (x+1)
  unfold multiplier budget
  rw [Nat.add_mul, Nat.mul_assoc 512, Nat.mul_assoc 2 C]
  omega

theorem positive (d n p m : ℕ) : EC.Pays (Verify.noMove d n p m) 1 := by
  unfold Verify.noMove
  apply EC.Pays.left
  intro K _ _ h x
  exact le_rfl

@[macro_inline] def execute (e : Parts v l C) (hi : 2 ≤ i) :
    Executes (v.plan i l) (multiplier C) :=
  fun d n p m k => by
    unfold plan
    split
    next h =>
      exact ((Launch.run (mount e hi n h) n p h.2.1).mono (bound C n h) le_rfl).relabel
        (by rw [mount_eq])
    next =>
      have ht := multiplier_large C (d+n+p+m+k+1)
      exact (Exit.noAt d n p m).transfer (positive d n p m) (by omega) (by omega)

end Rank2.OnlineLocal.Profile
