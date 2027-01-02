import NR15.Exception.JobSize

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Crew

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur NR15.Compact
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M v x y h : ℕ} [NeZero n]
  {i j : Fin n} {A B K : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {Y V X : Grid F}
  {m : Mem Bool} {w : Mem ℕ} {R D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {Z : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "tip" => Old.pin n κ

local notation "ars" => axisId a w v
local notation "ts" => timesId a κ w v
local notation "src" => point κ
local notation "val₀" => group κ w

variable {n₀ d₀ N₀ H₀ Q₀ b₀ a₀ l₀ k₀ t₀ v₀ : ι → ℕ}
  {f : ι → Replace.Packet F} {m₀ : ι → Mem Bool} {w₀ : ι → Mem ℕ}
  {X₀ Y₀ : ι → Grid F} {R₀ D₀ : ι → Directory}
  {Z₀ : Type} {z₀ : ι → Z₀}


theorem pay_coeff (p : Budget S) (κ : Paid F z₀ f S)
    (r : Paid F z₀ R₀ S) (d : Paid F z₀ D₀ S)
    (q : ∀ i, (Kernel.work (count (R₀ i)) (count (D₀ i)):ℝ) ≤ S i) :
    Paid F z₀ (fun i => coeff (f i) (R₀ i) (D₀ i)) S := by
  have e : Fixed F (fun y : ((Replace.Packet F × Directory × Directory) × ℕ) × ℕ =>
    entry y.1.1.1 (row y.1.1.2.2 y.1.2) (row y.1.1.2.1 y.2)) := by
    unfold entry Spur.raw Spur.point Compact.row
    circuit
  exact (κ.pair (r.pair d)).seq (Fixed.right.snd.fst.fst.fst.payRect Fixed.right.fst.fst.fst.fst
    e _ p (fun i => Kernel.rect_cost (by rw [Kernel.work,mul_comm,← Kernel.work]; exact q i)))

theorem pay_pivots (p : Budget S) (κ : Paid F z₀ f S)
    (r : Paid F z₀ R₀ S) (d : Paid F z₀ D₀ S)
    (q : ∀ i, (Kernel.work (count (R₀ i)) (count (D₀ i)):ℝ) ≤ S i) :
    Paid F z₀ (fun i => pivots (f i) (R₀ i) (D₀ i)) S := by
  have e : Fixed F (fun y : (Replace.Packet F × Directory × Directory) × ℕ =>
    whereIs y.1.2.1 (point y.1.1 (row y.1.2.2 y.2))) := by
    unfold whereIs Spur.point Compact.row
    circuit
  exact (κ.pair (r.pair d)).seq (Fixed.right.snd.fst.fst.fst.payTab (Fixed.num 0) e _ p
    (fun i => (Kernel.rect_cost (q i)).2.1))

theorem pay_block (p : Budget S) (l : Paid F z₀ l₀ S)
    (r : Paid F z₀ R₀ S) (x : Paid F z₀ X₀ S)
    (q : ∀ i, (Kernel.work (count (R₀ i)) (l₀ i):ℝ) ≤ S i) :
    Paid F z₀ (fun i => block (R₀ i) (l₀ i) (X₀ i)) S := by
  have e : Fixed F (fun y : ((ℕ × Directory × Grid F) × ℕ) × ℕ =>
    y.1.1.2.2 (row y.1.1.2.1 y.1.2) y.2) := by unfold Compact.row; circuit
  exact (l.pair (r.pair x)).seq (Fixed.right.fst.fst.fst.fst.payRect Fixed.left e _ p
    (fun i => Kernel.rect_cost (q i)))

theorem pay_scatter (p : Budget S) (r : Paid F z₀ R₀ S)
    (x : Paid F z₀ X₀ S) (y : Paid F z₀ Y₀ S)
    (q : ∀ i, (count (R₀ i):ℝ) ≤ S i) :
    Paid F z₀ (fun i => scatter (R₀ i) (X₀ i) (Y₀ i)) S := by
  have u : Budget (fun _ : ι => (1:ℝ)) := fun _ => le_rfl
  have e : Fixed F (fun y : (Directory × Grid F × Grid F) × ℕ =>
    y.1.2.2 (whereIs y.1.1 y.2)) := by unfold whereIs; circuit
  refine (r.pair (x.pair y)).seq (NR15.Scatter.paid_place (D:=R₀)
    (v:=fun i j => Y₀ i (whereIs (R₀ i) j)) p u (fun i => by simpa using q i)
    Paid.input.fst Paid.input.snd.fst (e.paid _ (u.pull Sigma.fst)))


end NR15.Exception.Crew
