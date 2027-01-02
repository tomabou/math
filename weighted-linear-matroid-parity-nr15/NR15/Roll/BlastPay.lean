import NR15.Roll.Paint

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
abbrev Job (F : Type) := (ℕ × ℕ) × Replace.Packet F × ℕ × Grid F

theorem paid_blast (h : Budget S) (p : ∀ i, (n₀ i:ℝ) ≤ S i)
    (t : ∀ i, (q₀ i:ℝ) ≤ S i)
    (u : ∀ i, (count (altered (n₀ i) (f i) (k₀ i)):ℝ) *
      ((count (active (q₀ i) (f i) (k₀ i) (X i)):ℝ)+1) ≤ S i) :
    Paid F (fun i => ((n₀ i,q₀ i),f i,k₀ i,X i))
      (fun i => blast (n₀ i) (q₀ i) (f i) (k₀ i) (X i)) S := by
  let Z := fun i => ((n₀ i,q₀ i),f i,k₀ i,X i)
  have g : Fixed F (fun z : Job F × ℕ => Spur.raw z.1.2.1 z.1.2.2.1 z.2) := by
    unfold Spur.raw Spur.point
    circuit
  have r : Fixed F (fun z : Job F => z.2.2.2 (Spur.point z.2.1 z.2.2.1)) := by
    unfold Spur.point
    circuit
  have x := Fixed.left.fst.payTab (.lit 0) g Z h p
  have y := r.paid Z h
  have w := Paid.input (F:=F) (a:=Z) (T:=S)
  have s := (w.fst.fst.pair x).seq (paid_live _ h p)
  have v := (w.fst.snd.pair y).seq (paid_live _ h t)
  exact ((w.snd.snd.snd.pair (s.pair v)).pair (x.pair y)).seq
    (paid_paint _ _ _ _ h u)


end NR15.Scatter
