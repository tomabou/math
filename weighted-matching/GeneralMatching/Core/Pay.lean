import GeneralMatching.Core.Kernel

/-! 1 回分の予算。初期化、試行準備、復元も個別に上から押さえる。 -/
namespace GM
open WM WM.Machine WM.Machine.Code Schedule
noncomputable section
namespace Cleanup
variable {J : Graph} {n Q k d a H : ℕ} {u : Stage} {p : Near.Plan}

namespace Proto

theorem init_cost (H : ℕ) (i : Input) (n : ℕ) (e : Cleanup.height H i = n)
    (cap : dimension i.1 i.2.length ≤ 2^n) (hh : H ≤ n) (len : (renumber i.2).length ≤ 2^n) :
    (init H).time i + 1 ≤ extra n := by
  have ht := (prepare H i).1
  have hr := GM.P.renumber_time i.2
  have hs := GM.P.startState_time n i.1 (renumber i.2)
  have hn : n < 2^n := Nat.lt_two_pow_self
  have sm : i.1 ≤ 2^n := by unfold dimension at cap; omega
  have em : i.2.length ≤ 2^n := by unfold dimension at cap; omega
  have := Nat.mul_le_mul_left n sm
  unfold init extra; scalar_time
  rw [e]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one] at hs ⊢
  omega

theorem trial_cost (p : Near.Plan) (H : ℕ) (i : Input) (v : Control Stage) (r : Coins.Row)
    (n : ℕ) (e : Cleanup.height H i = n) (cap : dimension i.1 i.2.length ≤ 2^n) (hh : H ≤ n) :
    (trial p H).time (i,v,r) + 1 ≤
      (GM.P.attempt p).time ((n,dimension i.1 i.2.length,v.1,Phase.width i.1 v.1),
        i.1,v.2.2,renumber i.2,r) + extra n := by
  obtain ⟨ht,hv⟩ := prepare H i
  have hr := GM.P.renumber_time i.2
  have hw := GM.P.width_time i.1 v.1
  have hn : n < 2^n := Nat.lt_two_pow_self
  have em : i.2.length ≤ 2^n := by unfold dimension at cap; omega
  unfold trial extra; scalar_time
  rw [e]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

theorem end_cost (c : Cleanup) (H : ℕ) (i : Input) (v : Control Stage)
    (n : ℕ) (e : Cleanup.height H i = n) (cap : dimension i.1 i.2.length ≤ 2^n) (hh : H ≤ n)
    (len : (c.solve (n,i.1,v.2.1,renumber i.2,v.2.2)).length ≤ 2^n) :
    (finish c H).time (i,v) + 1 ≤ c.code.time (n,i.1,v.2.1,renumber i.2,v.2.2) + extra n := by
  have ht := (prepare H i).1
  have hr := GM.P.renumber_time i.2
  have hs := GM.P.fetch_time n i.2 (c.solve (n,i.1,v.2.1,renumber i.2,v.2.2))
  have hn : n < 2^n := Nat.lt_two_pow_self
  have em : i.2.length ≤ 2^n := by unfold dimension at cap; omega
  have := Nat.mul_le_mul_left n em
  have := Nat.mul_le_mul_left n len
  unfold finish extra; scalar_time
  rw [e]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one] at hs ⊢
  omega

end Proto
end Cleanup
end
end GM

