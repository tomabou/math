import Rank2.Online.Halve
import Rank2.Online.Credit

/-! A common bisection budget for building a tree and sorting its keys. -/
set_option autoImplicit false
namespace Rank2.Online
variable {I : Type} {d h : ℕ}

theorem split_bounds (l : List I) (hd : l.length < d+1)
    (hn : 2 ≤ l.length) (hh : l.length ≤ 2^(h+1)) :
    let t := bisect l l
    t.val.1 ++ t.val.2 = l ∧ t.val.1.length < d ∧ t.val.2.length < d ∧
    t.val.1.length ≤ 2^h ∧ t.val.2.length ≤ 2^h ∧ t.val.2 ≠ [] ∧
    t.work ≤ 8*l.length+8 ∧ t.peak=0 := by
  obtain ⟨e,hl,hr,hp,hq,hw,ht⟩ := halves l hn
  rw [Nat.pow_succ] at hh
  exact ⟨e,by omega,by omega,by omega,by omega,List.ne_nil_of_length_pos hq,hw,ht⟩

def allot (h n : ℕ) : ℕ := 128*(h+1)*n + 8

theorem allot_sum {l r s : List I} (e : l++r=s) (hn : 2 ≤ s.length) (h : ℕ) :
    allot h l.length + allot h r.length + (64*s.length+16) ≤ allot (h+1) s.length := by
  have he := congrArg List.length e
  rw [List.length_append] at he
  unfold allot
  have hc : 128*(h+1)*l.length+128*(h+1)*r.length = 128*(h+1)*s.length := by
    rw [← Nat.mul_add,he]
  rw [show 128*(h+1+1) = 128*(h+1)+128 by omega,Nat.add_mul]
  omega

theorem allot_outer (n : ℕ) :
    allot (Nat.log 2 n+1) n + 16*n + 16 ≤ 256 * limit n * n + 24 := by
  unfold allot limit
  have hm : (Nat.log 2 n + 1 + 1)*n = (Nat.log 2 n)*n + 2*n := by
    rw [Nat.succ_mul,Nat.succ_mul]
    omega
  rw [Nat.mul_assoc 128,Nat.mul_assoc 256]
  change _ ≤ 256*((Nat.log 2 n+1+1)*n)+24
  omega

theorem covers (n : ℕ) : n ≤ 2^(Nat.log 2 n + 1) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le

end Rank2.Online
