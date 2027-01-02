import NR15.SweepScan.Scale

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

theorem total_amount (g : Fit x h σ) (a : Desk F) :
    credit x h σ a ≤ 2 * effort x.1.1 x.1.2 (keep x σ) := by
  let K := keep x σ
  let n := x.1.1
  let m := x.1.2
  have u : #((range n).filter fun i => i < m) ≤ m :=
    (card_le_card (t:=range m) (fun _ e => mem_range.mpr (mem_filter.mp e).2)).trans_eq (card_range _)
  have v : #((range n).filter fun i => i < m ∧ K i) ≤ cells K m :=
    card_le_card (fun _ e => mem_filter.mpr
      ⟨mem_range.mpr (mem_filter.mp e).2.1,(mem_filter.mp e).2.2⟩)
  refine le_trans (b:=∑ i ∈ range n,
      ((if i < m then cells K n else 0) +
      (if K i then m else 0) +
      (if i < m ∧ K i then n else 0) + cells K m + 1)) ?_ ?_
  · unfold credit
    apply sum_le_sum
    intro i _
    split
    · exact Nat.zero_le _
    · exact allocation g i
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,card_range]
  change _ + cells K n * m + _ + _ + _ ≤ 2 * effort n m K
  unfold effort
  nlinarith only [Nat.mul_le_mul_right (cells K n) u,Nat.mul_le_mul_right n v,
    Nat.zero_le (cells K n),Nat.zero_le (cells K m),Nat.zero_le m,Nat.zero_le n]

theorem total_le (g : Fit x h σ) (a : Desk F) (c : Window) :
    total x h σ a c + 1 ≤ ticket x σ := by
  have v := width_mono (keep x σ) x.1.1 (Nat.zero_le (here c))
  rw [at_zero] at v
  have w := Nat.mul_le_mul_right (cells (keep x σ) x.1.1+1)
    (Nat.sub_le (passes x) (c.1+1))
  have p := total_amount g a
  unfold total ticket
  rw [at_zero]
  unfold effort at p ⊢
  unfold passes at w ⊢
  split <;> nlinarith only [w,p,v,idle_le x σ a c,Nat.zero_le (cells (keep x σ) x.1.1),
    Nat.zero_le (cells (keep x σ) x.1.2),Nat.zero_le x.1.1,Nat.zero_le x.1.2,
    Nat.zero_le (x.1.1*cells (keep x σ) x.1.2),Nat.zero_le (x.1.2*cells (keep x σ) x.1.1)]


end NR15.Rake
