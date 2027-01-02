import NR15.Tier.WoCost
import NR15.Tier.WoUniform
import NR15.Tier.WhLedger
import NR15.Tier.WjBottom
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Radius NR15.Chamber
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


open Postorder.Split Contacts.Remap Branched.Refill Old Sparse
variable {file : Refill.File F} {vs : Fast.Ranges}
  {init : Fin n → ℤ} {form₀ : Form F (Fin n → F)}
  {o k m : ℕ} {rr : Route F n Y} {disp : Display F} {trial : Mem F}

variable [NeZero n]
local notation "r₀" => Old.replay τ file form₀
local notation "o₀" => Postorder.Split.cut (Prod.fst vs) k
local notation "l₀" => blockSize (Prod.fst vs) k
local notation "s₀" => pivotAt n file vs k
local notation "w₀" => paper file vs disp
local notation "count₀" => Prod.fst (Prod.fst vs) + Prod.fst (Prod.fst vs)

set_option maxHeartbeats 1100000
local notation "c₀" => rowBits n (Refill.File.rows file)
local notation "δ₀" => slack (Refill.File.rows file) π init
local notation "h₀" => handle file vs k
local notation "d₀" => Route.delay r₀ o₀ l₀
local notation "L₀" => Route.now r₀ o₀ l₀



open NR15.Watch
variable {q' : Fin n → ℤ} {i j : Fin n}

open NR15.Small.Screen.Dual.Terminal
open NR53.Branched.Reduce.Peel NR53.Phys.Reader.Collect.ByOwner
variable {π' p' : Fin n → ℤ} {vs' : Fast.Ranges} {μ : Fin n → Prop}


structure History (τ : Reprice.Task X n) (file : Refill.File F)
    (vs : Fast.Ranges) (disp : Display F)
    (r : Bool) (β : Spin.Structure (Fin n)) (π p init : Fin n → ℤ)
    (J C : Matrix (Fin n) (Fin n) F) (W : (Fin n → F) →ₗ[F] (Fin n → F))
    (w : Sparse.Stage F) : Prop where
  record : ∃ form₀ κ q' P G vs' op,
    Old.Scene τ file r β p init J C W vs.1 form₀ ∧
    DataAt τ file vs disp init form₀ ∧
    Trail τ file vs π init form₀ vs.1.1 κ q' P G ∧
    Stitched (slack file.rows π init) τ file β p init J C W
      (Gauge.resume κ q') (Gauge.charges κ q') (Gauge.quotes κ q') (Gauge.turn τ κ q' 1) ∧
    Indexed n file.rows (Gauge.resume κ q') vs' ∧
    Tinted n file.rows (Gauge.resume κ q') vs' ∧
    GaugeAt τ op (Gauge.turn τ κ q' 1) ∧
    w = (mount n file.rows (Gauge.resume κ q') file.root (Gauge.charges κ q') vs',op)

theorem History.trusted {w : Sparse.Stage F} (h : History τ file vs disp r β π p init J C W w) :
    Trusted δ₀ τ file β p init J C W w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a,b,_,d,v⟩ := h.record
  exact ⟨_,_,_,_,_,_,a,b,d,v⟩

end NR15.Small.Screen.Dual.Forecast.Sprint
