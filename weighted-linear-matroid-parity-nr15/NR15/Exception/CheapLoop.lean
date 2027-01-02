import NR15.Exception.CheapStep
import NR53.Amortized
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


theorem paid_cheap_step (v : ι → UpdateStep F)
    (u : ∀ i, (expense (v i).1.1.1.1.1 (v i).1.1.1.1.2
       (v i).1.1.1.2.2.1 (v i).1.1.1.2.2.2 (v i).1.2 : ℝ) ≤ S i) :
    Paid F v (fun i => cheapStep (v i).1.1.1.1.1 (v i).1.1.1.1.2 (v i).1.1.1.2.1
      (v i).1.1.1.2.2.1 (v i).1.1.1.2.2.2 (v i).1.2 (v i).2) S := by
  have r (i) : (((v i).1.1.1.1.1 + 1:ℕ):ℝ) ≤ S i :=
    (Nat.cast_le.mpr (small_fee ..)).trans (u i)
  have b : Budget S := fun i => (Nat.one_le_cast.mpr (Nat.succ_pos _)).trans (r i)
  have f : Fixed F (fun z : UpdateStep F => mask z.1.1.1.2.2.2 z.1.2) := by unfold mask; circuit
  unfold cheapStep
  refine Paid.choose b (f.paid _ b) Paid.input.snd (paid_update _ (b.pull Subtype.val) ?_ ?_)
  · exact fun i => (Nat.cast_le.mpr (Nat.le_succ _)).trans (r i)
  intro i
  apply le_trans _ (u i)
  dsimp only [expense,cost]
  rw [i.property, ite_eq_right (by decide)]
  push_cast
  exact le_add_of_nonneg_left (by positivity)

theorem paid_cheap (z : ∀ i, Bounds (N₀ i) (H₀ i) (b₀ i) (k₀ i) (r₀ i) (l₀ i) (s₀ i))
    (w : ∀ i, Thin (b₀ i) (k₀ i) (r₀ i) (s₀ i) (A₀ i) (D₀ i))
    (p : ι → Mem ℕ) (X : ι → Grid F)
    (b : Budget S) (q : ∀ i, (pool (N₀ i) (b₀ i) (k₀ i):ℝ) ≤ S i) :
    Paid F (fun i => ((((r₀ i,l₀ i),p i,A₀ i,D₀ i),X i),s₀ i))
      (fun i => cheap (r₀ i) (l₀ i) (p i) (A₀ i) (X i) (D₀ i) (s₀ i)) S := by
  let t := fun i => cheap (r₀ i) (l₀ i) (p i) (A₀ i) (X i) (D₀ i)
  let W := fun i j => (expense (r₀ i) (l₀ i) (A₀ i) (D₀ i) j:ℝ)
  have w₁ (i j) (_ : j < s₀ i) : 1 ≤ W i j :=
    Nat.one_le_cast.mpr ((Nat.succ_pos _).trans_le (small_fee ..))
  refine Paid.amortized (n:=s₀) (s:=t) b w₁ 1 ?_ Paid.input.snd Paid.input.fst.snd ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    refine le_trans ?_ (q i)
    unfold W
    exact_mod_cast total_expense (z i) (w i)
  exact ((Paid.input.fst.fst.fst.pair Paid.input.fst.snd).pair Paid.input.snd).seq
    (paid_cheap_step _ (fun _ => le_rfl))


end NR15.Exception.Kernel
