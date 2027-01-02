import NR15.Tier.WjPeer
import NR15.Tier.WhTrail
import NR15.Tier.WaPoint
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



variable {q' : Fin n → ℤ} {i j : Fin n}

open NR53.Branched.Reduce.Peel NR53.Phys.Reader.Collect.ByOwner

theorem Edge.clean (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀)
    (v : Wide n file.tape) (e : o ≤ file.count)
    (y : Edge τ file π init form₀ o κ q' P G)
    (w : Quiet ((r₀).owner o) π init i) :
    q' i = π i ∧ (spanAt κ i.val:ℤ) = (r₀).tall o i ∧
      ∀ j, Recording.label τ i ≠ Recording.label τ j →
        shared file.tape i j 0 o = shared κ i j 0 κ.1 := by
  have h (j) (k : Recording.label τ i ≠ Recording.label τ j) :
      shared file.tape i j 0 o = shared κ i j 0 κ.1 := by
    obtain ⟨_,_,_,s⟩ := take_prior a e form₀
    obtain ⟨_,_,t⟩ := y.point.table
    exact exact_shared s c e t y.exactAt w k
  have d := y.point.used i
  have n := abs_nonneg (q' i - init i)
  have l : (r₀).tall o i ≤ spanAt κ i.val := by
    rcases peer c v e i with z|⟨j,b,t⟩
    · omega
    rw [← t,h j b]
    exact shared_span _ _ _ _
  exact ⟨(sub_eq_zero.mp (abs_eq_zero.mp (by omega : |q' i - init i| = 0))).trans (w i rfl),
    by omega,h⟩

theorem Edge.close (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀)
    (v : Wide n file.tape)
    (y : Edge τ file π init form₀ file.count κ q' P G) (i : Fin n) :
    (r₀).tall file.count i ≤ (spanAt κ i.val:ℤ) + δ₀ := by
  have d := slack_nonneg file.rows π init
  rcases peer c v le_rfl i with z|⟨j,b,t⟩
  · omega
  have h := Terminal.point_bound a c y.point y.window b
  change |shared file.tape i j 0 file.count - shared κ i j 0 κ.1| ≤ δ₀ at h
  have h₁ : shared κ i j 0 κ.1 ≤ spanAt κ i.val := shared_span _ _ _ _
  rw [abs_le,t] at h
  omega

end NR15.Small.Screen.Dual.Forecast.Sprint
