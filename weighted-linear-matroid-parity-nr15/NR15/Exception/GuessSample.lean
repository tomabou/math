import NR15.Exception.Guess

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Kernel

open NR53 NR15.Compact NR15.Scatter Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M i j e : ℕ}
  {A B X Y V : Grid F} {p : Mem ℕ} {D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {r₀ l₀ N₀ H₀ b₀ k₀ s₀ t₀ : ι → ℕ} {p₀ : ι → Mem ℕ}
  {A₀ X₀ Y₀ : ι → Grid F} {D₀ : ι → Directory}




variable {J : Type} {z : ι → J}

theorem pay_sample (r₀ s₀ : ι → ℕ) (A : ι → Grid F) :
    Paid F (fun i => ((r₀ i,s₀ i),A i))
      (fun i => sample (r₀ i) (s₀ i) (A i)) (fun i => (work (r₀ i) (s₀ i):ℝ)) := by
  let a i := ((r₀ i,s₀ i),A i)
  let W := fun i => ((r₀ i+1:ℕ):ℝ)
  have b : Budget (fun i => (work (r₀ i) (s₀ i):ℝ)) :=
    fun _ => Nat.one_le_cast.mpr (work_pos ..)
  have q : Budget W := fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  refine Paid.tabulate (n:=s₀) (f:=fun i => weight (r₀ i) (A i))
    b q 1 ?_ Paid.input.fst.snd ((Fixed.num 0).paid _ b) ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    unfold W
    exact_mod_cast (show s₀ i*(r₀ i+1) ≤ work (r₀ i) (s₀ i) by
      unfold work;rw [mul_comm];exact Nat.mul_le_mul_left _ (Nat.le_succ _))
  let x := fun i : Tick s₀ => (a i.1,i.2.val)
  have e := q.pull (fun i : Tick s₀ => i.1)
  have u : Fixed F (fun v : ((ℕ × ℕ) × Grid F) × ℕ => (v.1.1.1,v.1.2 v.2)) := by circuit
  exact ((u.paid x e).seq (paid_live (fun i : Tick s₀ => A i.1 i.2.val) e
    (n₀:=fun i => r₀ i.1) (fun _ => Nat.cast_le.mpr (Nat.le_succ _)))).fst.fst.fst

theorem pay_pick (b : Budget S) (u : ∀ i, (s₀ i:ℝ) ≤ S i)
    (pb : Paid F z b₀ S) (pk : Paid F z k₀ S) (pr : Paid F z r₀ S)
    (ps : Paid F z s₀ S) (pv : Paid F z (fun i => sample (r₀ i) (s₀ i) (A₀ i)) S) :
    Paid F z (fun i => chosen (b₀ i) (k₀ i) (r₀ i) (s₀ i) (A₀ i)) S := by
  let a i := ((b₀ i,k₀ i),(r₀ i,s₀ i),sample (r₀ i) (s₀ i) (A₀ i))
  have f : Fixed F (fun v : ((ℕ × ℕ) × (ℕ × ℕ) × Mem ℕ) × ℕ =>
      decide (v.1.1.1 < v.1.1.2^8) ||
        decide (4*(v.1.2.1.1+v.1.2.1.2)*v.1.1.2 < 2000*v.1.1.2^3*v.1.2.2 v.2)) := by
    simp only [pow_succ,pow_zero,one_mul]
    circuit
  have e := ((pb.pair pk).pair ((pr.pair ps).pair pv)).seq
    (Fixed.right.fst.snd.payTab (Fixed.bit false) f a b u)
  refine (e.congr (f:=fun i => tab false (s₀ i) (major (b₀ i) (k₀ i) (r₀ i) (s₀ i) (A₀ i)))
    ?_ |>.pair ps).seq (pay_build _ b u)
  intro i
  funext t
  by_cases h : t < s₀ i
  · simp only [a, sample, major,tab_in _ _ h]
  exact (tab_out _ _ (not_lt.mp h)).trans (tab_out _ _ (not_lt.mp h)).symm


end NR15.Exception.Kernel
