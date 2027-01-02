import NR15.Exception.MapFew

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


theorem pay_axis (p : Budget S) (a : Paid F z₀ a₀ S)
    (u : ∀ i, (a₀ i:ℝ) ≤ S i) (w : Paid F z₀ w₀ S) (v : Paid F z₀ v₀ S) :
    Paid F z₀ (fun i => axisId (a₀ i) (w₀ i) (v₀ i)) S := by
  have e : Fixed F (fun y : (ℕ × Mem ℕ × ℕ) × ℕ => decide (y.1.2.1 y.2 = y.1.2.2)) := by circuit
  have x := (a.pair (w.pair v)).seq (Fixed.left.payTab (Fixed.bit false) e _ p u)
  exact (x.pair a).seq (pay_build _ p u)

theorem pay_marks (p : Budget S) (n : Paid F z₀ n₀ S)
    (u : ∀ i, (n₀ i:ℝ) ≤ S i) (w : Paid F z₀ w₀ S) (m : Paid F z₀ m₀ S) (v : Paid F z₀ v₀ S) :
    Paid F z₀ (fun i => marksId (n₀ i) (w₀ i) (m₀ i) (v₀ i)) S := by
  have e : Fixed F (fun y : (ℕ × Mem ℕ × Mem Bool × ℕ) × ℕ =>
      decide (y.1.2.1 y.2 = y.1.2.2.2) && y.1.2.2.1 y.2) := by circuit
  have x := (n.pair (w.pair (m.pair v))).seq (Fixed.left.payTab (Fixed.bit false) e _ p u)
  exact (x.pair n).seq (pay_build _ p u)

theorem pay_times (p : Budget S) (a : Paid F z₀ a₀ S) (κ : Paid F z₀ f S)
    (u : ∀ i, ((f i).1:ℝ) ≤ S i) (w : Paid F z₀ w₀ S) (v : Paid F z₀ v₀ S) :
    Paid F z₀ (fun i => timesId (a₀ i) (f i) (w₀ i) (v₀ i)) S := by
  have e : Fixed F (fun y : (Replace.Packet F × ℕ × Mem ℕ × ℕ) × ℕ =>
      eligible y.1.2.1 y.1.1 y.1.2.2.1 y.1.2.2.2 y.2) := by
    unfold eligible group Spur.point
    circuit
  have x := (κ.pair (a.pair (w.pair v))).seq (Fixed.left.fst.payTab (Fixed.bit false) e _ p u)
  exact (x.pair κ.fst).seq (pay_build _ p u)

theorem pay_first (p : Budget S) (z : Paid F z₀ t₀ S) (κ : Paid F z₀ f S)
    (u : ∀ i, (t₀ i:ℝ) ≤ S i) (w : Paid F z₀ w₀ S) :
    Paid F z₀ (fun i => first (f i) (w₀ i) (t₀ i)) S := by
  have e : Fixed F (fun y : (ℕ × Replace.Packet F × Mem ℕ) × ℕ =>
      decide (group y.1.2.1 y.1.2.2 y.2 = group y.1.2.1 y.1.2.2 y.1.1)) := by
    unfold group Spur.point
    circuit
  have x := (z.pair (κ.pair w)).seq (Fixed.left.payTab (Fixed.bit false) e _ p u)
  have h : Fixed F (fun y : Directory => decide (count y = 0)) := by unfold Compact.count; circuit
  exact ((x.pair z).seq (pay_build _ p u)).thenFixed h p


end NR15.Exception.Crew
