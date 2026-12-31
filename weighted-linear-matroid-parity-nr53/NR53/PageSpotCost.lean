import NR53.PageSpotTape

/-! Retain the search directory when preparing a new archive from the old piles. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split.Pages.Compressed
open NR53.Postorder.Split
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
variable {lit : Mem Bool} {d₀ : ℕ}

open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}

variable {U : List (Fin x.width)} {δ : ℝ}

open Replace
variable {z' : Record F} {i₀ : Fin x.width}
variable {y₀ : Draft F}

open Phys.Reader.Collect.Balance

theorem guide_final (e : 0 < δ) (a : ι → Operand F) (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, ValidInput (a i).1 (a i).2 (Z i)) (S : ι → Book F)
    (g : ∀ i, RightSums (a i).1 (a i).2 (S i)) :
    Paid F (fun i => readyData (a i) (S i))
      (fun i => spots (a i))
      (fun i => finalBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length) := by
  let D := fun i => readyData (a i) (S i)
  let B := fun i => finalBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length
  have q := Paid.input (F:=F) (a:=D) (T:=B)
  have k := q.fst.fst
  have r := q.fst.seq ((paid_ranks (fun i => bareRank (ranks (a i).1 (a i).2))
    (fun i => bare_ranks _ (ranking_valid (w i)))).mono
    (fun i => (package (w i) e).2.1))
  have r := r.congr (fun i => bare_bids (ranks (a i).1 (a i).2))
  let E := fun i => minimal (a i).1 (a i).2 (S i)
  have y : Paid F D E B :=
    (q.fst.snd.fst.pair (q.snd.fst.pair (k.fst.snd.fst.snd.pair (q.snd.snd.pair r)))).pair
      (k.snd.fst.pair k.snd.snd.snd)
  have m (i) : ((access F).job (assemble (E i))).shape.Sound := by
    unfold E
    rw [same_job (w i) (g i)]
    exact (w i).sound
  have j := y.seq (((elementary F).paid_compute e E m).mono (fun i => (package (w i) e).1))
  have b := j.congr (fun i => same_compute (w i) (g i))
  exact (k.pair b).seq ((paid_spots a Z w).mono (fun i => (package (w i) e).2.2))

theorem guide_from_sums {Y : Type} {y : ι → Y} (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, ValidInput (a i).1 (a i).2 (Z i)) (S : ι → Book F)
    (g : ∀ i, RightSums (a i).1 (a i).2 (S i))
    (u : Paid F y (fun i => thin (a i)) T) (v : Paid F (fun i => (y i,packetStart (a i))) S T)
    (h : ∀ i, directoryFee δ (a i) (Z i).length ≤ T i) :
    Paid F y (fun i => spots (a i)) T := by
  have g₁ (i) : 0 ≤ planBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length :=
    (zero_le_one.trans (row_budget ..)).trans (plan_bounds (w i) e).1
  have g₂ (i) : 0 ≤ finalBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length := by
    apply le_trans _ (package (w i) e).2.2
    exact zero_le_one.trans (bill_budget ..)
  have t := u.seq ((paid_layout e a Z w).mono (fun i =>
    (le_add_of_nonneg_right (g₂ i)).trans (h i)))
  have b := (Paid.input.pair t).seq v
  exact (t.fst.pair (t.snd.pair b)).seq ((guide_final e a Z w S g).mono (fun i =>
    (le_add_of_nonneg_left (g₁ i)).trans (h i)))

theorem guide_from_piles (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, ValidInput (a i).1 (a i).2 (Z i)) (M : ι → Mem (Pile F)) (h : ι → ℕ)
    (g : ∀ i, Uses (a i).2.width (a i).2.1 (M i))
    (r : ∀ i, Bounded (M i) (a i).2.width (h i)) :
    Paid F (fun i => (thin (a i),M i))
      (fun i => spots (a i))
      (fun i => archiveBill δ (a i) (Z i).length (h i)) := by
  let b := fun i => packetStart (a i)
  refine guide_from_sums e a Z w (fun i => samples (M i) (b i))
    (fun i => right_samples (w i) (g i)) Paid.input.fst ?_ (fun i => (fit_bill (w i) e (h i)).1)
  exact (Paid.input.fst.snd.pair Paid.input.snd).seq
    ((paid_samples (fun i => (M i,b i)) h r).mono (fun i => (fit_bill (w i) e (h i)).2))

end NR53.Postorder.Split.Pages.Compressed
