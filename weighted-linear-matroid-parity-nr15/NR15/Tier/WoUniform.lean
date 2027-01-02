import NR15.Tier.WbDispatch
import NR15.Tier.WnLive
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


open Postorder.Split Contacts.Remap Branched.Refill Old Gauge Sparse
variable [NeZero n] {file : Refill.File F}
  {init π' p' : Fin n → ℤ} {cuts : Postorder.Split.Table} {form₀ : Form F (Fin n → F)}
  {o : ℕ} {rr : Route F n Y}

open NR15.Radius NR53.Branched.Reduce.Peel NR53.Phys.Reader.Collect.ByOwner
variable {δ₀ : ℤ} {i j : Fin n} {vs vs' : Fast.Ranges}
local notation "r₀" => Old.replay τ file form₀
local notation "file₁" => emptyPage n (Refill.File.rows file) (Refill.File.root file) (padAxes π' 0) κ'
local notation "r₁" => Old.replay τ file₁ H₀
local notation "c₀" => rowBits n (Refill.File.rows file)
local notation "c₁" => Recording.label τ
set_option maxHeartbeats 1200000

def Tinted (n a : ℕ) (κ : Replace.Packet F) (vs : Fast.Ranges) :=
  ∃ bit, NR15.Radius.Uniform (rowBits n a) κ vs.1 bit

theorem first_tinted (F : Type) [Field F] [DecidableEq F] (n a : ℕ) :
    Tinted n a (firstTape F n) noneAt := by
  exact ⟨fun _ => false,fun k h => (Nat.not_lt_zero _ h).elim,
    fun k h => (Nat.not_lt_zero _ h).elim⟩

theorem ready_tinted (w : Licensed n a z) :
    Tinted n a (Observed.result n z).1 (directory n a z) := by
  have t := uniform_pages w.ready.valid
  change NR15.Radius.Uniform (Phys.Bands.colors n (Retie.lit n a)) (Observed.result n z).1
    (directory n a z).1 _ at t
  rw [Retie.lit_bits] at t
  exact ⟨_,t⟩

end NR15.Small.Screen.Dual.Terminal
