import NR15.Roll.Blast

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scatter

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur NR15.Compact
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {m : Mem Bool} {Y : Grid F}
  {ι : Type*} {S U : ι → ℝ}
  {n₀ q₀ k₀ H₀ N₀ M₀ : ι → ℕ} {g₀ : ι → Mem Bool}
  {f : ι → Replace.Packet F} {X : ι → Grid F}

omit [NeZero n]

theorem paid_live (x : ι → Mem F) (w : Budget S) (e : ∀ i, (n₀ i:ℝ) ≤ S i) :
    Paid F (fun i => (n₀ i,x i)) (fun i => live (n₀ i) (x i)) S := by
  have h : Fixed F (fun z : (ℕ × Mem F) × ℕ => decide (z.1.2 z.2 ≠ 0)) := by circuit
  have a := Fixed.left.payTab (Fixed.bit false) h (fun i => (n₀ i,x i)) w e
  exact (a.pair Paid.input.fst).seq (pay_build _ w e)

abbrev Mix (F : Type) := (Grid F × Directory × Directory) × Mem F × Mem F

theorem paid_paint (d v : ι → Directory) (x y : ι → Mem F)
    (h : Budget S)
    (e : ∀ i, (count (d i):ℝ) * ((count (v i):ℝ)+1) ≤ S i) :
    Paid F (fun i => ((X i,d i,v i),x i,y i))
      (fun i => paint (X i) (d i) (v i) (x i) (y i)) S := by
  let A := fun i => ((X i,d i,v i),x i,y i)
  let U := fun i => (count (v i):ℝ)+1
  let b : Budget U := fun i => le_add_of_nonneg_left (Nat.cast_nonneg _)
  let r := fun i => count (d i)
  let l := fun j : Tick r => row (d j.1) j.2.val
  let t := fun (i : ι) j k => X i j k + x i j * y i k
  refine paid_place (D:=d) (v:=fun i j => place (v i) (X i j) (t i j)) h b e
    Paid.input.fst.snd.fst Paid.input.fst.fst ?_
  let B := fun j : Tick r => (A j.1,l j)
  let T := fun j : Tick r => U j.1
  have w : Budget T := fun j => b j.1
  have f₁ : Fixed F (fun z : Mix F × ℕ => z.1.1.1 z.2) := by circuit
  have f₂ : Fixed F (fun z : (Mix F × ℕ) × ℕ =>
      z.1.1.1.1 z.1.2 z.2 + z.1.1.2.1 z.1.2 * z.1.1.2.2 z.2) := by circuit
  exact paid_place (D:=fun j : Tick r => v j.1) (v:=fun j => t j.1 (l j)) (a₀:=B)
    w (U:=fun _ => 1) (fun _ => le_rfl)
    (fun i => by rw [mul_one];exact le_add_of_nonneg_right zero_le_one)
    Paid.input.fst.fst.snd.snd (f₁.paid _ w) (f₂.paid _ (fun _ => le_rfl))


end NR15.Scatter
