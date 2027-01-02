import NR15.Tier.SrLicensed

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


open Postorder.Split Contacts.Remap Branched.Refill

theorem result_bill (s : ∀ i, Licensed (n₀ i) (a₀ i) (Z i)) :
    Paid F (fun i => Uncut.thin (Z i)) (fun i => Observed.result (n₀ i) (Z i))
      (fun i => rate (n₀ i) (a₀ i)) := by
  have d : (0:ℝ) < 1/2 := by norm_num
  exact (Observed.pay d (fun i => (s i).start) (fun i => (s i).ready)).grow 360000 fun i =>
    by rw [Nat.cast_ofNat];exact (s i).shape.total (s i).start (s i).rows (s i).length d le_rfl

theorem index_bill (s : ∀ i, Licensed (n₀ i) (a₀ i) (Z i)) :
    Paid F (fun i => Uncut.thin (Z i)) (fun i => indexAt (n₀ i) (a₀ i) (Z i))
      (fun i => rate (n₀ i) (a₀ i)) := by
  have d : (0:ℝ) < 1/2 := by norm_num
  exact (pay_index d (fun i => (s i).start) (fun i => (s i).ready)).grow 360000 fun i =>
    by rw [Nat.cast_ofNat];exact (s i).shape.total (s i).start (s i).rows (s i).length d le_rfl

theorem Licensed.count (h : Licensed n a z) :
    (directory n a z).1.1 ≤ 4*a+2 := by
  have b := h.ready.valid.result.2
  change (directory n a z).1.1 ≤ 4*(Bands.rowSet n (Retie.lit n a)).card+2+0 at b
  rw [row_count h.rows,add_zero] at b
  exact b

theorem Licensed.map (h : Licensed n a z)
    (book : Footprint r (Observed.result n z).1 β root π p σ J C M)
    (labels : Mem ℕ) (fees : Mem ℤ) :
    Fast.Good (emptyPage n a labels fees (Observed.result n z).1) (directory n a z) :=
  correct_ranges book (Runs.from_update h.ready.valid) (correct_spots h.ready.valid)
    rfl labels fees a

theorem dir_bill (s : ∀ i, Licensed (n₀ i) (a₀ i) (Z i)) :
    Paid F (fun i => Uncut.thin (Z i)) (fun i => directory (n₀ i) (a₀ i) (Z i))
      (fun i => rate (n₀ i) (a₀ i)) := by
  let T := fun i => rate (n₀ i) (a₀ i)
  let t := fun i => (Observed.result (n₀ i) (Z i)).1
  have b : Budget T := fun _ => rate_pos _ _
  have m (i) : (n₀ i:ℝ) ≤ T i :=
    (le_add_of_nonneg_right zero_le_one).trans (rate_room _ _)
  have p := Paid.input (F:=F) (a:=fun i => Uncut.thin (Z i)) (T:=T)
  have u := p.fst.fst.fst.fst.fst.fst.congr (fun i => (s i).start.count)
  have y := (u.pair (result_bill s).fst).seq (paid_layout b m t)
  exact (y.pair (index_bill s)).seq ((Fast.paid_spans _).grow 100 fun i => by
    rw [Nat.cast_ofNat];exact tape_le (s i).length (s i).count)

theorem keys_bill (s : ∀ i, Licensed (n₀ i) (a₀ i) (Z i)) :
    Paid F (fun i => Uncut.thin (Z i)) (fun i => Retie.keys (n₀ i) (Observed.result (n₀ i) (Z i)).1)
      (fun i => rate (n₀ i) (a₀ i)) := by
  have d : (0:ℝ) < 1/2 := by norm_num
  exact (pay_keys d (fun i => (s i).start) (fun i => (s i).ready)).grow 360000 fun i =>
    by rw [Nat.cast_ofNat];exact (s i).shape.total (s i).start (s i).rows (s i).length d le_rfl

theorem post_bill (s : ∀ i, Licensed (n₀ i) (a₀ i) (Z i)) (labels₀ : ι → Mem ℕ) :
    Paid F (fun i => (labels₀ i,Uncut.thin (Z i)))
      (fun i => post (n₀ i) (a₀ i) (labels₀ i) (Z i))
      (fun i => rate (n₀ i) (a₀ i)) := by
  let T := fun i => rate (n₀ i) (a₀ i)
  let t := fun i => Observed.result (n₀ i) (Z i)
  have b : Budget T := fun _ => rate_pos _ _
  have m (i) : (n₀ i:ℝ) ≤ T i :=
    (le_add_of_nonneg_right zero_le_one).trans (rate_room _ _)
  have p := Paid.input (F:=F) (a:=fun i => (labels₀ i,Uncut.thin (Z i))) (T:=T)
  have dim := p.snd.fst.fst.fst.fst.fst.congr (fun i => (s i).start.size)
  have u := p.snd.seq (result_bill s)
  have f := (dim.fst.pair u.snd.snd).seq (pay_copy n₀ (fun i => (t i).2.2) b m)
  have page := pay_page dim.fst dim.snd p.fst f u.fst b
  exact ((page.pair (p.snd.seq (dir_bill s))).pair (p.snd.seq (keys_bill s))).pair u.snd.fst


end NR15.Small.Screen.Dual.Terminal

