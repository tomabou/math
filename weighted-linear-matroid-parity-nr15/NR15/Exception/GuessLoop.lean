import NR15.Exception.GuessPass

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




abbrev Source (F : Type) := ℕ × (ℕ × ℕ) × Grid F

theorem pay_explore
    (z : ∀ i, Bounds (N₀ i) (H₀ i) (b₀ i) (k₀ i) (r₀ i) (l₀ i) (s₀ i))
    (A : ι → Grid F)
    (b : Budget S) (q : ∀ i, (pool (N₀ i) (b₀ i) (k₀ i):ℝ) ≤ S i) :
    Paid F (fun i => (b₀ i,(r₀ i,s₀ i),A i))
      (fun i => explore (b₀ i) (r₀ i) (s₀ i) (A i) (s₀ i)) S := by
  let W := fun i => (work (r₀ i) (s₀ i):ℝ)
  let J := fun i => (b₀ i,(r₀ i,s₀ i),A i)
  let V := fun i => explore (b₀ i) (r₀ i) (s₀ i) (A i)
  have w : Budget W := fun _ => Nat.one_le_cast.mpr (work_pos ..)
  have y i : W i ≤ S i := (Nat.cast_le.mpr (z i).allocated).trans (q i)
  have h := Paid.input (F:=F) (a:=J) (T:=S)
  have s := h.snd.fst.snd
  have l := (h.snd.seq ((pay_sample r₀ s₀ A).mono y))
  have v := pay_pick b (fun i => (rect_cost (y i)).2.1) h.fst
    (s.thenFixed (Fixed.var.inc (Fixed.num 1)) b) h.snd.fst.fst s l
  refine Paid.amortized (n:=s₀) (s:=V) (U:=fun i _ => W i) b
    (fun i _ _ => w i) 1 ?_ s v ?_
  · intro i
    rw [Nat.cast_one,one_mul,sum_const,card_range,nsmul_eq_mul]
    exact le_trans (by unfold W; exact_mod_cast (z i).loop : (s₀ i:ℝ)*W i ≤ (pool (N₀ i) (b₀ i) (k₀ i):ℝ)) (q i)
  have c : Fixed F (fun x : (Source F × ℕ) × Directory =>
      (((x.1.1.1,x.1.1.2.1.2-x.1.2),x.1.1.2),x.2)) := by circuit
  let a := fun i : Tick s₀ => ((J i.1,i.2.val),V i.1 i.2.val)
  exact (c.paid a (w.pull (fun i : Tick s₀ => i.1))).seq
    (paid_attempt (fun i : Tick s₀ => A i.1) (fun i => V i.1 i.2.val) (fun i => b₀ i.1)
      (fun i => s₀ i.1-i.2.val) (fun i => r₀ i.1) (fun i => s₀ i.1))


end NR15.Exception.Kernel
