import NR15.Exception.BatchPrice
import NR15.Run.Compile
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


abbrev TestIn (F : Type) := (ℕ × ℕ) × (ℕ × ℕ) × Grid F

theorem paid_select (z : ∀ i, Bounds (N₀ i) (H₀ i) (b₀ i) (k₀ i) (r₀ i) (l₀ i) (s₀ i))
    (A : ι → Grid F)
    (b : Budget S) (q : ∀ i, (pool (N₀ i) (b₀ i) (k₀ i):ℝ) ≤ S i) :
    Paid F (fun i => ((b₀ i,k₀ i),(r₀ i,s₀ i),A i))
      (fun i => chosen (b₀ i) (k₀ i) (r₀ i) (s₀ i) (A i)) S := by
  let a := fun i => ((b₀ i,k₀ i),(r₀ i,s₀ i),A i)
  let W := fun i => (work (r₀ i) (s₀ i):ℝ)
  have w : Budget W := fun i => Nat.one_le_cast.mpr (work_pos ..)
  have b₀' : ∀ i, W i ≤ S i := fun i => (Nat.cast_le.mpr (z i).allocated).trans (q i)
  have sw (i) : (s₀ i:ℝ) ≤ S i := (rect_cost (b₀' i)).2.1
  let v := fun i => tab false (s₀ i) (major (b₀ i) (k₀ i) (r₀ i) (s₀ i) (A i))
  have y : Paid F a v S := by
    refine Paid.tabulate (n:=s₀) (f:=fun i => major (b₀ i) (k₀ i) (r₀ i) (s₀ i) (A i))
      b w 1 ?_ Paid.input.snd.fst.snd ((Fixed.bit false).paid _ b) ?_
    · intro i
      rw [Nat.cast_one,one_mul]
      refine le_trans ?_ (q i)
      unfold W
      exact_mod_cast (z i).loop
    let x := fun j : Tick s₀ => (a j.1,j.2.val)
    have e := w.pull (fun j : Tick s₀ => j.1)
    have g : Fixed F (fun z : TestIn F × ℕ => (z.1.2.1.1,z.1.2.2 z.2)) := by circuit
    have d := (g.paid x e).seq (paid_live (fun j : Tick s₀ => A j.1 j.2.val) e
      (n₀:=fun j => r₀ j.1) (fun j => (rect_cost (show W j.1 ≤ W j.1 from le_rfl)).1))
    have c : Fixed F (fun z : (TestIn F × ℕ) × ℕ =>
      decide (z.1.1.1.1 < z.1.1.1.2^8) ||
        decide (4*(z.1.1.2.1.1+z.1.1.2.1.2)*z.1.1.1.2 < 2000*z.1.1.1.2^3*z.2)) := by
      simp only [pow_succ,pow_zero,one_mul]
      circuit
    exact (Paid.input.pair d.fst.fst.fst).thenFixed c e
  exact (y.pair Paid.input.snd.fst.snd).seq (pay_build _ b sw)


end NR15.Exception.Kernel
