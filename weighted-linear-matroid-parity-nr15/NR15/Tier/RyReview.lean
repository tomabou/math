import NR15.Tier.RxReview

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r p h n m l o j d W : ℕ}
  {T : Selection r} {book : Layout p T n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ} {u : ι → Review.Data F}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}


def labelBill (n d W H k : ℕ) := Review.cost 0 n d 0 + 120000000 * Observed.rate W H * k

structure LocalBudget (w : Review.Data F) (n d W H k : ℕ) [NeZero n] : Prop where
  ready : Review.Ready w
  size : w.width = n
  rows : w.rows = d
  cols : ∀ j ∈ w.active, w.cols j ≤ W
  cap : w.cap = H
  gentle : w.Gentle
  demand : w.changed.card ≤ k

theorem Supply.price (z : Supply w book α K P A)
    (inc : ∀ i, w.start n i ≤ w.old n i + 8)
    (u : ∀ j ∈ w.active, w.cols j ≤ W) :
    LocalBudget w n w.rows W w.cap w.changed.card := by
  refine ⟨z.ready.ready,z.ready.width,rfl,u,rfl,?_,le_rfl⟩
  intro i hi
  exact inc ⟨i,hi.trans_eq z.ready.width⟩

theorem LocalBudget.time (v : LocalBudget w n d W h l) :
    w.tariff w.boundFee ≤ labelBill n d W h l := by
  have c : ∑ j ∈ w.active, w.demand j ≤ 2*l :=
    v.ready.demand.trans (v.demand.trans (by omega))
  have b : ∀ j ∈ w.active, w.height j ≤ h := fun _ u =>
    (v.ready.cap u).trans_eq v.cap
  unfold labelBill Review.Data.tariff
  rw [v.size,v.rows]
  exact add_le_add_right (Review.total_changed v.cols b c) _

def repairData (solver : Sparse.Input F → Sparse.Stage F) (w : Review.Data F) :=
  (Review.hot_output solver w,Review.archiveAll solver w)

theorem paced_repair [∀ i, NeZero (n₀ i)] (g : HotSolves solver)
    (z : ∀ i, LocalBudget (u i) (n₀ i) (b₀ i) (W₀ i) (h₀ i) (k₀ i)) :
    Paced F u (fun i => repairData solver (u i))
      (fun i => labelBill (n₀ i) (b₀ i) (W₀ i) (h₀ i) (k₀ i))
      (fun i => logFactor (allot (n₀ i))) := by
  obtain ⟨j⟩ := Phys.Uncut.issuer F
  have d i := (z i).gentle
  have r i := (z i).ready
  have a := Review.ComponentPaced.run j g Review.Data.boundFee_nonneg (Review.service j g) d r
  have b := Review.ComponentPaced.archive j g Review.Data.boundFee_nonneg (Review.service j g) d r
  exact ((a.pair b).mono (fun i => (z i).time)).cap (fun i => by
    unfold Review.Data.depth
    rw [(z i).size])

end NR53.Repair.Actual.Middle.Veil

