import NR53.PageSparseBackward
import NR53.PageSparseBill

/-! A view of a job with no materialized old columns. Every auxiliary array is independent of those columns once the split table and charges have been fixed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n o j t k l m : ℕ}
variable {w : Plan} {a b : Cursor} {i : ℕ}
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}
open Phys.Bands
namespace Pages
namespace Compressed
variable {lit : Mem Bool} {d₀ : ℕ}

open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}

variable {U : List (Fin x.width)} {δ : ℝ}

open Replace
variable {z' : Record F} {i₀ : Fin x.width}
variable {y₀ : Draft F}

open Phys.Reader.Collect.Balance

def archiveBill (δ : ℝ) (a : Operand F) (l h : ℕ) :=
  sparsePrice δ a.2.width a.2.count (rowSet a.2.width a.1).card l h

theorem fit_bill (v : ValidInput lit x U) (e : 0 < δ) (h : ℕ) :
    let B := archiveBill δ (lit,x) U.length h
    directoryFee δ (lit,x) U.length ≤ B ∧
      sumFee x.width h (table (build lit x)).1 ≤ B := by
  have p := price_split δ (lit,x) U.length h
  have a := (zero_le_one.trans (row_budget ..)).trans (plan_bounds v e).1
  have b := (zero_le_one.trans (bill_budget ..)).trans (package v e).2.2
  have c : 0 ≤ directoryFee δ (lit,x) U.length := add_nonneg a b
  refine ⟨(le_add_of_nonneg_right (zero_le_one.trans (sum_min ..))).trans p,?_⟩
  refine le_trans ?_ ((le_add_of_nonneg_left c).trans p)
  exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr v.result.2) le_rfl)
    (zero_le_one.trans (value_min ..))

theorem paid_from_piles (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, ValidInput (a i).1 (a i).2 (Z i)) (M : ι → Mem (Pile F)) (h : ι → ℕ)
    (g : ∀ i, Uses (a i).2.width (a i).2.1 (M i))
    (r : ∀ i, Bounded (M i) (a i).2.width (h i)) :
    Paid F (fun i => (thin (a i),M i))
      (fun i => ((a i).2.refreshed,(update (a i).1 (a i).2).1))
      (fun i => archiveBill δ (a i) (Z i).length (h i)) := by
  let b := fun i => packetStart (a i)
  refine paid_from_sums e a Z w (fun i => samples (M i) (b i))
    (fun i => right_samples (w i) (g i)) Paid.input.fst ?_ (fun i => (fit_bill (w i) e (h i)).1)
  exact (Paid.input.fst.snd.pair Paid.input.snd).seq
    ((paid_samples (fun i => (M i,b i)) h r).mono (fun i => (fit_bill (w i) e (h i)).2))

end Compressed
end Pages
end NR53.Postorder.Split
