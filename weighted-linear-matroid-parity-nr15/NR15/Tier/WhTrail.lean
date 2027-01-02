import NR15.Tier.WgEq
import NR15.Tier.WgFinish
import NR15.Tier.TzOnward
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




/-- A certified intermediate frontier of a single local repricing. -/
structure Edge (τ : Reprice.Task X n) (file : Refill.File F) (π init : Fin n → ℤ)
    (form₀ : Form F (Fin n → F)) (o : ℕ) (κ : Replace.Packet F)
    (q p : Fin n → ℤ) (G : Matrix (Fin n) (Fin n) F) : Prop where
  point : Point τ (Old.replay τ file form₀) file.rows (rowBits n file.rows) init o κ q p G
  window : Window ((Old.replay τ file form₀).price o) p G (slack file.rows π init)
  exactAt : NR15.Radius.Exact ((Old.replay τ file form₀).owner o) π init
    ((Old.replay τ file form₀).price o) p G

/-- The checkpoints remember the actual physical evolution, including repeated shears
with a common pivot that were processed as one event. -/
inductive Trail (τ : Reprice.Task X n) (file : Refill.File F) (vs : Fast.Ranges) (π init : Fin n → ℤ)
    (form₀ : Form F (Fin n → F)) :
    ℕ → Replace.Packet F → (Fin n → ℤ) → (Fin n → ℤ) → Matrix (Fin n) (Fin n) F → Prop
  | start (e : Edge τ file π init form₀ (cut vs.1 0) (firstTape F n) init init 1) :
    Trail τ file vs π init form₀ 0 (firstTape F n) init init 1
  | move {k : ℕ} {κ : Replace.Packet F} {q p : Fin n → ℤ}
      {G D : Matrix (Fin n) (Fin n) F} {z : Cabinet F}
      (before : Trail τ file vs π init form₀ k κ q p G)
      (run : Laid τ (Old.replay τ file form₀) (cut vs.1 k) (blockSize vs.1 k) (pivotAt n file vs k) file.rows (rowBits n file.rows) κ q p G z)
      (exit : Clearance τ (Old.replay τ file form₀) (cut vs.1 k) (blockSize vs.1 k) (pivotAt n file vs k) (rowBits n file.rows) z D)
      (after : Edge τ file π init form₀ (cut vs.1 (k+1)) (record (Uncut.thin (conclude z)))
        (leafPrice n (Uncut.thin (conclude z))) (evalAt n (conclude z).1.1.1.2)
        (exiting D (pivotAt n file vs k) (Route.columns (Old.replay τ file form₀) (cut vs.1 k) (blockSize vs.1 k)))) :
    Trail τ file vs π init form₀ (k+1) (record (Uncut.thin (conclude z)))
      (leafPrice n (Uncut.thin (conclude z))) (evalAt n (conclude z).1.1.1.2)
      (exiting D (pivotAt n file vs k) (Route.columns (Old.replay τ file form₀) (cut vs.1 k) (blockSize vs.1 k)))

theorem Trail.edge {q₀ : Fin n → ℤ} (t : Trail τ file vs π init form₀ k κ q₀ p G) :
    Edge τ file π init form₀ o₀ κ q₀ p G := by
  cases t with
  | start u => exact u
  | move _ _ _ e => exact e

end NR15.Small.Screen.Dual.Forecast.Sprint

