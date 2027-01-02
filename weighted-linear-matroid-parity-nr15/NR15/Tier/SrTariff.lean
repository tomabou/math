import NR15.Tier.SrSplice

/-! The scan of changed top components has a fixed cost proportional to
width times row count, plus the local jobs on those components. The
page-level allowance includes both copies and repaired appends. -/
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
variable [NeZero n]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable [NeZero m] {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}

namespace Data

def blank (D : Data F) : Data F := (D.1,D.2.1,D.init,0)

def slot (D : Data F) (j : ℕ) := step 0 D.blank j

def tariff (D : Data F) (fees : ℕ → ℝ) :=
  cost 0 D.width D.rows 0 + ∑ j ∈ D.active, fees j

def installment (D : Data F) (fees : ℕ → ℝ) (j : ℕ) :=
  D.slot j + if D.accept j = true ∧ D.cool j ≠ true then fees j else 0

theorem slot_width (D : Data F) (j : ℕ) : (D.width:ℝ)+1 ≤ D.slot j :=
  step_width 0 D.blank j

theorem slot_pos (D : Data F) (j : ℕ) : 1 ≤ D.slot j := step_pos ..

theorem slot_count (h : Ready D) : (D.size:ℝ) ≤ D.slot j := by
  have s := h.short
  have t : D.rows ≤ D.width := Data.bound
  refine le_trans ?_ (base_le ..)
  change (D.size:ℝ) ≤ 7*((D.width:ℝ)+1)
  exact_mod_cast (by omega : D.size ≤ 7*(D.width+1))

theorem slot_display (a : D.accept j = true) :
    (D.height j:ℝ)*D.cols j ≤ D.slot j :=
  display_le (D:=D.blank) a

theorem slot_copy (r : Ready D) (a : j ∈ D.used) :
    Relay.price (Relay.copy D.file D.runs j (D.blocks j) D.width) ≤ D.slot j :=
  relay_le (D:=D.blank) (Data.live.mp a).2 (r.local_size a).1 r.short (r.local_size a).2
    le_rfl

theorem slot_shrink (r : Ready D) (a : j ∈ D.used) :
    Relay.price (shrink D j (D.blocks j) (D.ids j)) ≤ D.slot j :=
  relay_le (D:=D.blank) (Data.live.mp a).2 (r.local_size a).1 r.short (r.local_size a).2
    (D.column_bound j)

theorem slot_grow (r : Ready D) (a : j ∈ D.used)
    (v : Report (D.cols j) (D.height j) result) :
    Relay.price (grow D.width (D.ids j) result) ≤ D.slot j := by
  apply relay_le (D:=D.blank) (Data.live.mp a).2 _ _ v.blocks le_rfl
  · exact (Relay.count_expand v.good).trans_le v.count
  exact v.blocks.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (r.row_bound a)) _)

theorem slot_fee (z : Ready D) (t : j < D.size) (issuer : Issuer F) (g : HotSolves solver) :
    Splice.fee (hot_item solver D j).1 ≤ D.slot j := by
  by_cases h : D.accept j = true
  · have u := Data.live.mpr ⟨t,h⟩
    rw [hot_item,ite_eq_left h,hot_act]
    split
    · exact (Splice.issued_le _).trans (slot_copy z u)
    exact (Splice.issued_le _).trans (slot_grow z u (z.hot_trace u issuer g).2)
  rw [hot_item,ite_eq_right h]
  exact (Splice.vacant_le D.width).trans_le (slot_width ..)

theorem total (z : Ready D) :
    ∑ j ∈ range D.size, D.slot j ≤ cost 0 D.width D.rows 0 := by
  have a : (D.size:ℝ) ≤ 4*((D.rows:ℝ)+1) :=
    by exact_mod_cast (by have h := z.short; omega : D.size ≤ 4*(D.rows+1))
  have q : ∑ k ∈ D.used, extra 0 D.blank k =
      80*(∑ k ∈ D.used, ((D.cols k:ℝ)+1))*((D.rows:ℝ)+1) +
      8*(∑ k ∈ D.used, ((D.height k:ℝ)+1))*((D.width:ℝ)+1) +
      (∑ k ∈ D.used, ((D.cols k:ℝ)+1))*weight 0 D.width 0 := by
    simp only [extra,← sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
    rfl
  unfold slot step
  rw [sum_add_distrib,← sum_filter,sum_const,card_range,nsmul_eq_mul]
  change (D.size:ℝ)*(7*((D.width:ℝ)+1)) + ∑ j ∈ D.used, extra 0 D.blank j ≤ _
  rw [q]
  have w := weight_nonneg 0 D.width 0
  have l := z.sums.1
  have r := z.sums.2
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right a (by positivity))
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left l (by norm_num)) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (by norm_num)) (by positivity)))
      (mul_le_mul_of_nonneg_right l w))) ?_
  unfold cost
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem amortized (z : Ready D) (fees : ℕ → ℝ) :
    ∑ j ∈ range D.size, D.installment fees j ≤ D.tariff fees := by
  unfold installment tariff
  rw [sum_add_distrib,← sum_filter,active,used,filter_filter]
  exact add_le_add (total z) le_rfl

theorem slot_le {fees : ℕ → ℝ} (a : ∀ j, 0 ≤ fees j) (j : ℕ) :
    D.slot j ≤ D.installment fees j :=
  le_add_of_nonneg_right (ite_nonneg (a j) le_rfl)

theorem fee_le {fees : ℕ → ℝ} (a : j ∈ D.active) :
    fees j ≤ D.installment fees j := by
  have t := Data.active_mem.mp a
  rw [installment,ite_eq_left ⟨(live.mp t.1).2,t.2⟩]
  exact le_add_of_nonneg_left (zero_le_one.trans (slot_pos ..))

theorem fee_room {fees : ℕ → ℝ} (a : ∀ j, 0 ≤ fees j) :
    (D.width:ℝ)+1 ≤ D.tariff fees :=
  (cost_room ..).trans (le_add_of_nonneg_right (sum_nonneg fun j _ => a j))

end Data
end NR53.Repair.Actual.Forest.Review
