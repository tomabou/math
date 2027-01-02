import NR15.Tier.XuPost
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
open NR53.Phys.Uncut NR15.Small.Screen.Archive
variable {q' : Fin n → ℤ} {i j : Fin n}



open NR53.Branched.Reduce.Peel NR53.Phys.Reader.Collect.ByOwner
local notation "z₀'" => zeroInput τ (Refill.File.rows file)
local notation "y₁" => emptyPage n (Refill.File.rows file) (stamp τ) (padAxes q' 0) κ
local notation "r₁" => Old.replay τ y₁ H₀

variable {F₀ : Form F (Fin n → F)} {q₁ p₁ : Fin n → ℤ}
local notation "y₂" => emptyPage n (Refill.File.rows file) (stamp τ) (padAxes q₁ 0) κ'
local notation "r₂" => Old.replay τ y₂ F₀

open NR15.Canopy NR15.Small.Screen.Dual.Terminal NR15.Vote
variable {Λ : ℤ} {μ : Fin n → Prop} {w₂ v₂ : Route F n (Fin n)}
  {m' : ℕ} {vs' : Fast.Ranges}
local notation "G₀" => Gauge.turn τ κ' q₁ (1 : Matrix (Fin n) (Fin n) F)
local notation "cc" => checkpoints (Prod.fst vs)

variable {H₁ : Form F (Fin n → F)}
local notation "κ₂" => Gauge.resume κ' q₁
local notation "y₃" => emptyPage n (Refill.File.rows file) (Refill.File.root file)
  (padAxes (Gauge.charges κ' q₁) 0) κ₂
local notation "r₃" => Old.replay τ y₃ H₁


theorem resumed_wide (a : Old.Source τ file r β π p π J C W) :
    Wide n (Gauge.resume file.tape π) := by
  obtain ⟨γ,y⟩ := Gauge.trimmed a.book (Branched.sign_odd c₀)
    (fees:=padAxes π 0) (fun i => (pad_axis _ _ i).symm) a.toll
  obtain ⟨xs,_,d⟩ := y.trace
  let x := Retie.job n (Gauge.fresh file.tape π).1 (Gauge.fresh file.tape π).2.2
  intro k h
  change ¬Tiny (Branched.Reduce.Peel.zone x.width x.refreshed k)
  rw [Forest.fresh_zone x k h]
  exact wide d _ h

theorem Trail.wide (t : Trail τ file vs π init form₀ vs.1.1 κ' q₁ p₁ D)
    (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀) :
    Wide n κ₂ := by
  have e := t.edge
  rw [c.flow.blocks.last] at e
  obtain ⟨β₁,M₁,d⟩ := e.point.table
  have m := Edge.projected a c le_rfl d
  have z := resumed_wide (file:=y₂) (π:=q₁) m
  exact z

end NR15.Small.Screen.Dual.Forecast.Sprint
