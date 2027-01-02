import NR15.Tier.SrTariff

/-! Test the leaf prices under a zero-cap page allowance. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n} {heads : Mem ℕ} {lit : Mem Bool}

variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}

namespace Cursor

abbrev base (u : Cursor F) := u.1.slot u.2
def emptyCap (u : Cursor F) : Cursor F := (u.1.blank,u.2)
abbrev bill (u : Cursor F) (fees : ℕ → ℝ) := u.1.installment fees u.2
def cold (u : Cursor F) := u.1.cool u.2

variable {a₀ : ι → Cursor F} {u : Cursor F}

theorem base_pos (u : Cursor F) : 1 ≤ u.base := Data.slot_pos ..

theorem width_base (u : Cursor F) : (u.width:ℝ) ≤ u.base :=
  (le_add_of_nonneg_right zero_le_one).trans (Data.slot_width ..)

theorem cols_base (u : Cursor F) : (u.cols:ℝ) ≤ u.base :=
  (Nat.cast_le.mpr (u.1.column_bound u.2)).trans u.width_base

theorem height_base (u : Cursor F) : (u.height:ℝ) ≤ u.base := by
  obtain ⟨_,g,_⟩ := Restart.sorted u.mark u.1.lit u.width
  exact (Nat.cast_le.mpr g.bound).trans u.cols_base

theorem paid_blank (a : ι → Cursor F) :
    Paid F a (fun i => (a i).emptyCap) (fun i => (a i).base) :=
  (show Fixed F (fun u : Cursor F => u.emptyCap) by circuit).paid _ (fun i => (a i).base_pos)

theorem base_ids (a : ι → Cursor F) :
    Paid F a (fun i => (a i).ids) (fun i => (a i).base) :=
  (paid_blank a).seq (paid_ids _ 0)

theorem base_mark (a : ι → Cursor F) :
    Paid F a (fun i => (a i).mark) (fun i => (a i).base) :=
  (paid_blank a).seq (paid_mark _ 0)

theorem base_empty (a : ι → Cursor F) :
    Paid F a (fun i => Splice.empty F (a i).width) (fun i => (a i).base) :=
  (paid_blank a).seq (paid_empty _ 0)

theorem paid_cool (a : ι → Cursor F) :
    Paid F a (fun i => (a i).cold) (fun i => (a i).base) := by
  let X := Cursor F × Mem Bool
  let b := fun x : (X × ℕ) × Bool =>
    let u := x.1.1.1
    let k := x.1.2
    x.2 && (!x.1.1.2 k || decide (u.file.table.2 k = u.1.init k))
  have q : Fixed F b := by unfold b; circuit
  have f := fixed_width (Fixed.var (F:=F) (X:=X)).fst.fst
  exact (Paid.input.pair (base_mark a)).seq (f.payScan (.bit true) q _
    (fun i => (a i).base_pos) (fun i => (a i).width_base))

theorem base_span (h : ∀ i, Ready (a₀ i).1) :
    Paid F a₀ (fun i => (a₀ i).span) (fun i => (a₀ i).base) := by
  have p := Fixed.var (F:=F) (X:=Cursor F)
  have t := Fixed.var (F:=F) (X:=Cursor F × ℕ)
  have q := (fixed_key t.fst.fst t.snd).eq (fixed_key t.fst.fst t.fst.snd)
  exact (p.fst.fst.fst.snd.fst.fst.enumerate q a₀ (fun i => (a₀ i).base_pos)
    (fun i => Data.slot_count (h i))).fst

end Cursor
end NR53.Repair.Actual.Forest.Review
