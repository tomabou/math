import Rank2.Internal.DiffSearch
import Rank2.OnlineFast.Schedule
import Rank2.Auto.Emit

/-! A bit of a label in the range [0,n) is read by integer division
and remainder. The divisor is built by repeated doubling once per
mask. Even the intermediate divisor is at most max 1 n. -/
set_option autoImplicit false
namespace Rank2.OnlineBool
open Internal.BoolMM Online
variable {k n : ℕ} {A : Wire}

def double : ℕ → Run ℕ
  | 0 => .step 1 4
  | k+1 =>
    let t := double k
    .step (t.val+t.val) (t.work+8)

theorem double_ok (k : ℕ) :
    (double k).val = 2^k ∧ (double k).work = 4+8*k ∧ (double k).peak = 0 := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ j ih =>
    simp [double,Run.step,ih.1,ih.2.1,pow_succ,Nat.mul_succ,Nat.add_assoc]

theorem double_small (s : Digit n) (h : k ≤ s.1.val) : (double k).val ≤ max 1 n := by
  rw [(double_ok _).1]
  have hl : k ≤ Nat.log 2 n := h.trans (Nat.le_of_lt_succ s.1.isLt)
  by_cases hn : n = 0
  · subst n
    simp at hl
    simp [hl]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans
    ((Nat.pow_log_le_self 2 hn).trans (le_max_right ..))

def digitRun (s : Digit n) : EC (digit (A:=A) s) 1025 10 := by
  obtain ⟨hv,hw,hp⟩ := double_ok s.1.val
  have hi : s.1.val ≤ n := (Nat.le_of_lt_succ s.1.isLt).trans (Nat.log_le_self _ _)
  have ht : AtLeast (digit (A:=A) s) n :=
    AtLeast.weaken (AtLeast.tab (I:=Fin n) _) (by rw [Fintype.card_fin])
  refine EC.prepareEq (c:=1024) (a:=8) (d:=1) (fun _ => double s.1.val)
    hv (le_trans ?_ (Listing.base_fee n)) hp (fun t he => ?_) ht
  · omega
  · unfold digit
    refine (EC.tab (a:=0) (fun i => ?_) (by rw [Auto.feeFin];decide)).up (by rw [Auto.feeFin];decide)
    exact (EC.flag (decide (decide (i.val/t%2=1) = s.2))).adjust
      (by rw [he,Nat.testBit_eq_decide_div_mod_eq])

end Rank2.OnlineBool

