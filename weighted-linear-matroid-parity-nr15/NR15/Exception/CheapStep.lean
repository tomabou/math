import NR15.Exception.CheapCost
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


abbrev UpdateIn (F : Type) := ((ℕ × ℕ) × Mem ℕ × Grid F × Directory) × Grid F
abbrev UpdateStep (F : Type) := (UpdateIn F × ℕ) × Grid F

theorem paid_update (v : ι → UpdateStep F) (b : Budget S)
    (r : ∀ i, ((v i).1.1.1.1.1:ℝ) ≤ S i)
    (u : ∀ i, (count (live (v i).1.1.1.1.1 ((v i).1.1.1.2.2.1 (v i).1.2)):ℝ) *
       (((v i).1.1.1.1.2:ℝ) + 1) ≤ S i) :
    Paid F v (fun i => place (live (v i).1.1.1.1.1 ((v i).1.1.1.2.2.1 (v i).1.2))
        (v i).2 (fun j => tab 0 (v i).1.1.1.1.2 (fun l => (v i).2 j l +
          (v i).1.1.1.2.2.1 (v i).1.2 j * (v i).2 ((v i).1.1.1.2.1 (v i).1.2) l))) S := by
  let a := fun i => (v i).1.1.1.2.2.1 (v i).1.2
  let n := fun i => (v i).1.1.1.1.1
  let l := fun i => (v i).1.1.1.1.2
  let x := fun i j => tab 0 (l i) (fun m => (v i).2 j m +
    a i j * (v i).2 ((v i).1.1.1.2.1 (v i).1.2) m)
  have f : Fixed F (fun z : UpdateStep F => (z.1.1.1.1.1,z.1.1.1.2.2.1 z.1.2)) := by circuit
  have d := (f.paid v b).seq (paid_live (n₀:=n) a b r)
  have q : Budget (fun i => (l i:ℝ)+1) := fun i => le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine paid_place (D:=fun i => live (n i) (a i)) (v:=x) b q u d Paid.input.snd ?_
  have g : Fixed F (fun z : (UpdateStep F × ℕ) × ℕ => z.1.1.2 z.1.2 z.2 +
      z.1.1.1.1.1.2.2.1 z.1.1.1.2 z.1.2 *
      z.1.1.2 (z.1.1.1.1.1.2.1 z.1.1.1.2) z.2) := by circuit
  exact Fixed.left.fst.fst.fst.fst.snd.payTab (Fixed.lit 0) g _ (q.pull Sigma.fst)
    (fun _ => le_add_of_nonneg_right zero_le_one)


end NR15.Exception.Kernel
