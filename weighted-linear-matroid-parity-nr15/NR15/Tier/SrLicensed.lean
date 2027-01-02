import NR15.Tier.SrQuota

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Terminal
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Observed
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K C D G J R : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Phys.Reader.Collect Roll
open Branched
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ}
  {labels : Mem ℕ} {fees : Mem ℤ} {c : Mem F} {l : ℕ} {grid : Grid F}
  {ans : Cabinet F × Grid F} {base : Mem ℕ} {y : Roll.Layer F}
  {κ' : Replace.Packet F} {M₀ : Mem (Pile F)} {β' : Spin.Structure (Fin n)}
open Postorder.Split.Pages Postorder.Split.Pages.Compressed Collect.Splitter
variable {Y : Type} {q : Fin n → Y} {ι : Type*} {δ : ℝ} {time : ι → ℝ}
  {n₀ a₀ b₀ : ι → ℕ} {Z : ι → Cabinet F} {Z₀ : ι → Reduce.Peel.State F}
  {zp : Reduce.Peel.State F} {Y₀ : ι → Roll.Layer F}
open Wedge.Spin.Fold
variable {xs : List (Slip F (Fin n))} {b : Slip F (Fin n)}
  {y₀ : Refill.File F} {z₀ : Cabinet F}



theorem Quota.reader (g : Quota n a z) (s : Source n a z) (u : a ≤ n) :
    readerFee (Roll.layer z) ≤ 350000*rate n a := by
  have c := g.events s u
  have d := (logFactor_mono g.height).trans (archive_log n)
  have p : readerFee (Roll.layer z) ≤
      ((n+12*(n*(2*a+2)+2*(12*(32*a+17)*n*logFactor n))+4)*(logFactor n+12*logFactor n):ℕ) := by
    simp only [readerFee,Splitter.rate,firstView,s.rapid.size]
    exact Nat.cast_le.mpr (Nat.mul_le_mul (by omega) (by omega))
  refine p.trans ?_
  unfold Observed.rate
  push_cast
  rw [← sub_nonneg];ring_nf;positivity

theorem sparse_bill (m : δ ≤ 1/2) (u : a ≤ n) :
    sparsePrice δ n (10*n) a 0 (archiveRoom n) ≤ 2000*rate n a := by
  have b := price_bound m u
  have h := top_le n
  have d := archive_log n
  unfold sparsePrice
  refine le_trans (b:=2*(600*rate n a) +
    20*((a:ℝ)+0+1)*((10*n:ℕ)+((n:ℝ)+1)*((↑(8*logFactor n:ℕ):ℝ)+↑(12*logFactor n:ℕ)+1))) ?_ ?_
  · simp only [Nat.cast_zero]
    gcongr
  unfold Observed.rate
  push_cast
  rw [← sub_nonneg];ring_nf;positivity

/-! The entire postprocessing of a completed local move is uniformly implementable at the stated rate. The input is just the public answer cabinet. -/
theorem Quota.total (g : Quota n a z) (s : Source n a z) (u : a ≤ n)
    (c : (Observed.result n z).1.1 ≤ 10*n) (e : 0 < δ) (m : δ ≤ 1/2) :
    Observed.bill δ n a z ≤ 360000*rate n a := by
  have v := g.reader s u
  have t := Nat.cast_le (α:=ℝ) |>.mpr (g.packed s)
  rw [Observed.result,Observed.length] at c
  have h : price δ n a z (stack n z) ≤ sparsePrice δ n (10*n) a 0 (archiveRoom n) :=
    price_mono e le_rfl c (row_count u).le le_rfl g.height
  refine (add_le_add (add_le_add (add_le_add v le_rfl) t) (h.trans (sparse_bill m u))).trans ?_
  unfold Observed.rate
  push_cast
  rw [← sub_nonneg];ring_nf;positivity

structure Licensed (n a : ℕ) (z : Cabinet F) : Prop where
  start : Source n a z
  ready : Allowed n a z (stack n z)
  shape : Quota n a z
  rows : a ≤ n
  length : (Observed.result n z).1.1 ≤ 10*n


end NR15.Small.Screen.Dual.Terminal

