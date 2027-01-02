import NR15.Tier.SrCount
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

open NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Radius
set_option maxHeartbeats 900000


def Data.Gentle (D : Data F) := ∀ i < D.width, D.init i ≤ D.file.table.2 i + 8

theorem Focus.eligible (f : Focus D book α J side j γ b (D.ids j) e)
    (l : D.Gentle) : fitsJump (localInput D j) := by
  intro k a
  have k₀ : k < m := a.trans_eq f.order.size
  let i : Fin m := ⟨k,k₀⟩
  change localFees (D.ids j) D.init i.val ≤ localFees (D.ids j) D.file.table.2 i.val + 8
  rw [f.order.fee,f.order.fee]
  exact l _ ((e i).isLt.trans_eq f.ready.width.symm)

theorem Focus.speed_le (f : Focus D book α J side j γ b (D.ids j) e) :
    speed (localInput D j) m ≤ D.demand j := by
  let r := fun i : Fin m => (e i).val
  unfold speed widthDiff Data.demand
  refine card_le_card_of_injOn r ?_ ?_
  · intro i u
    obtain ⟨_,v⟩ := mem_filter.mp u
    change localFees (D.ids j) D.file.table.2 i.val ≠ localFees (D.ids j) D.init i.val at v
    rw [f.order.fee,f.order.fee] at v
    exact Data.delta_mem.mpr ⟨(e i).isLt.trans_eq f.ready.width.symm,v,
      (f.area (e i)).mp (active e f.full.size i)⟩
  intro i _ i' _ q
  exact e.injective (Fin.ext q)

theorem Ready.local_bounds (s : Ready D) (e : j ∈ D.used) (l : D.Gentle) :
    0 < D.cols j ∧ fitsJump (localInput D j) ∧
      speed (localInput D j) (D.cols j) ≤ D.demand j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,q⟩ := s
  obtain ⟨_,_,_,f⟩ := q.focus (Data.live.mp e).1 (Data.live.mp e).2
  let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
  exact ⟨f.nonempty,f.eligible l,f.speed_le⟩

def Data.boundFee (D : Data F) (j : ℕ) :=
  3*money (D.cols j) (D.height j) (min (D.demand j) (D.height j))

theorem Data.boundFee_nonneg (D : Data F) (j : ℕ) : 0 ≤ D.boundFee j :=
  mul_nonneg (by norm_num) (zero_le_one.trans (NR15.Small.Screen.Dual.Forecast.Sprint.enough ..))

theorem Data.hot_le {v : ℕ} (l : v ≤ D.demand j) :
    money (D.cols j) (D.height j) (min v (2*D.height j+2)) ≤ D.boundFee j := by
  have t : min v (2*D.height j+2)+1 ≤ 3*(min (D.demand j) (D.height j)+1) := by omega
  have u := (Nat.cast_le (α:=ℝ)).mpr t
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at u
  unfold Data.boundFee money
  rw [mul_left_comm 3]
  exact mul_le_mul_of_nonneg_left u
    (mul_nonneg (by norm_num) (zero_le_one.trans (rate_pos ..)))

end NR53.Repair.Actual.Forest.Review
