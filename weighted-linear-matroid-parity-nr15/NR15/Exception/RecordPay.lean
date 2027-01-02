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


abbrev RecordIn (F : Type) := ((ℕ × ℕ) × Mem ℕ × Grid F)
abbrev StepIn (F : Type) := (RecordIn F × ℕ) × Grid F × Grid F

theorem paid_record (v : ι → StepIn F) (b : Budget S)
    (r : ∀ i, (work (v i).1.1.1.1 (v i).1.1.1.2:ℝ) ≤ S i) :
    Paid F v (fun i => record (v i).1.1.1.1 (v i).1.1.1.2 (v i).1.2 (v i).1.1.2.1
      (v i).1.1.2.2 (v i).2) S := by
  have u : Fixed F (fun z : StepIn F × ℕ =>
      z.1.2.1 (z.1.1.1.2.1 z.1.1.2) z.2 + unitRow F z.1.1.2 z.2) := by
    unfold unitRow
    circuit
  have g := Fixed.left.fst.fst.snd.payTab (Fixed.lit (0:F)) u v b
    (fun i => (rect_cost (r i)).2.1)
  have h : Fixed F (fun z : ((StepIn F × Mem F) × ℕ) × ℕ =>
      z.1.1.1.2.1 z.1.2 z.2 + z.1.1.1.1.1.2.2 z.1.1.1.1.2 z.1.2 * z.1.1.2 z.2) := by circuit
  have j : Fixed F (fun z : StepIn F × Mem F => store z.1.2.2 z.1.1.2 z.2) := by circuit
  exact (Paid.input.pair g).seq ((Fixed.left.fst.fst.fst.fst.payRect
    Fixed.left.fst.fst.fst.snd h _ b (fun i => rect_cost (r i))).pair (j.paid _ b))

theorem paid_history (z : ∀ i, Bounds (N₀ i) (H₀ i) (b₀ i) (k₀ i) (r₀ i) (l₀ i) (s₀ i))
    (p : ι → Mem ℕ) (A : ι → Grid F)
    (b : Budget S) (q : ∀ i, (pool (N₀ i) (b₀ i) (k₀ i):ℝ) ≤ S i) :
    Paid F (fun i => ((r₀ i,s₀ i),p i,A i))
      (fun i => history (r₀ i) (s₀ i) (p i) (A i) (s₀ i)) S := by
  let t := fun i => history (r₀ i) (s₀ i) (p i) (A i)
  let W := fun i => (work (r₀ i) (s₀ i):ℝ)
  have w : Budget W := fun i => Nat.one_le_cast.mpr (work_pos ..)
  have f : Fixed F (fun _ : RecordIn F => ((fun _ _ => 0 : Grid F),(fun _ _ => 0 : Grid F))) := by circuit
  refine Paid.loop (n:=s₀) (s:=t) b w 1 ?_ Paid.input.fst.snd (f.paid _ b) ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    refine le_trans ?_ (q i)
    unfold W
    exact_mod_cast (z i).loop
  exact paid_record _ (w.pull Sigma.fst) (fun _ => le_rfl)


end NR15.Exception.Kernel
