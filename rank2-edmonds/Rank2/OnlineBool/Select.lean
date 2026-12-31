import Rank2.Internal.Exact

/-! Trial division for the auxiliary modulus. Test every divisor and
each candidate in the guaranteed interval. The prime is computed
at execution time, with the cost included in every Boolean product. -/
set_option autoImplicit false
namespace Rank2.OnlineBool
variable {m p k n : ℕ}

def trial (p : ℕ) : ℕ → Run Bool
  | 0 => .step (decide (2 ≤ p)) 8
  | j+1 =>
    let t := trial p j
    .step (t.val && decide (2 ≤ j → ¬ j ∣ p)) (t.work+16)

theorem trial_ok (p k : ℕ) :
    (trial p k).val = true ↔ 2 ≤ p ∧ ∀ j < k, 2 ≤ j → ¬ j ∣ p := by
  induction k with
  | zero => simp [trial,Run.step]
  | succ k ih =>
    rw [trial]
    simp only [Run.step,Bool.and_eq_true,decide_eq_true_eq,ih,Nat.forall_lt_succ_right]
    exact and_assoc

theorem trial_cost (p k : ℕ) : (trial p k).work = 8+16*k := by
  induction k with
  | zero => simp [trial,Run.step]
  | succ k ih => simp [trial,Run.step,ih,Nat.mul_succ,add_assoc]

@[simp] theorem trial_prime (p : ℕ) : (trial p p).val = true ↔ p.Prime := by
  rw [trial_ok,Nat.prime_def_lt']
  exact and_congr_right fun _ => forall_congr' fun _ => ⟨fun h a b => h b a,fun h b a => h a b⟩

def search (n : ℕ) : ℕ → Run ℕ
  | 0 => .step 0 4
  | j+1 =>
    let t := search n j
    let p := n+j+1
    let r := trial p p
    .step (if r.val then p else t.val) (t.work+r.work+16)

theorem search_ok (h : ∃ p, p.Prime ∧ n < p ∧ p ≤ n+k) :
    let q := (search n k).val
    q.Prime ∧ n < q ∧ q ≤ n+k := by
  induction k with
  | zero => obtain ⟨_,_,_,_⟩ := h;omega
  | succ k ih =>
    simp only [search,Run.step,trial_prime]
    split
    · exact ⟨by assumption,by omega,by omega⟩
    · obtain ⟨p,hp,hl,hu⟩ := h
      have hne : p ≠ n+k+1 := by rintro rfl; contradiction
      obtain ⟨ha,hb,hc⟩ := ih ⟨p,hp,hl,by omega⟩
      exact ⟨ha,hb,by omega⟩

theorem search_cost (hk : k ≤ n) :
    (search n k).work ≤ 4 + (24+32*n)*k := by
  induction k with
  | zero => simp [search,Run.step]
  | succ k ih =>
    have hi := ih (by omega)
    rw [search,Nat.mul_succ]
    simp only [Run.step,trial_cost]
    omega

def modulus (m : ℕ) := search (1+m) (1+m)

theorem modulus_ok (m : ℕ) :
    let p := (modulus m).val
    p.Prime ∧ 1+m < p ∧ p ≤ 2*(1+m) := by
  rw [two_mul]
  apply search_ok
  rw [← two_mul]
  exact Nat.exists_prime_lt_and_le_two_mul (1+m) (by omega)

theorem modulus_cost (m : ℕ) :
    (modulus m).work ≤ 64*(modulus m).val^2 := by
  have hs := search_cost (n:=1+m) le_rfl
  have h := (modulus_ok m).2.1
  exact hs.trans (by nlinarith)

end Rank2.OnlineBool

