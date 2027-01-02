import NR15.Tier.IjLight
import NR15.Tier.IkLight
import NR15.Tier.YfResult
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


open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

theorem History.lit {w : Sparse.Stage F}
    (h : History τ file vs disp r β π p init J C W w)
    (a : Old.Source τ file r β π p init J C W)
    (gate : Set (Fin n) → Bool → Prop) (u : Light.Balanced (c₀) gate) (i : Fin n) :
    amount n w.1.1.1.tape (c₀) gate i ≤ amount n file.tape (c₀) gate i := by
  obtain ⟨form,κ₁,q₂,P₂,D₂,w₁,op,c,f,t,s,g',l',u',rfl⟩ := h.record
  obtain ⟨γ,D,M,y,e,d⟩ := s.outcome a
  let x := emptyPage n file.rows file.root (padAxes (Gauge.charges κ₁ q₂) 0) (Gauge.resume κ₁ q₂)
  have a₁ : Fast.Good x w₁ := g'.good _ _
  obtain ⟨H₁,z⟩ := y.scene a₁.partition
  have a₀ := t.edge
  rw [f.flow.blocks.last] at a₀
  obtain ⟨β₁,M₁,d₁⟩ := a₀.point.table
  have m := Edge.projected a c le_rfl d₁
  refine le_trans ?_ (t.prepared a c f u i)
  exact after_resume (y':=x) (F₀:=H₁) m rfl (fun i => (pad_axis _ _ i).symm) z.flow.rows gate i

end NR15.Small.Screen.Dual.Forecast.Sprint
