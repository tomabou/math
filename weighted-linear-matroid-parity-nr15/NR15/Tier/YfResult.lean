import NR15.Tier.YfPost
import NR15.Tier.WoHistory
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

open Gauge
variable {w : Sparse.Stage F} {v₁ : Diagonal F}
local notation "cst" => Gauge.charges κ' q₁
local notation "nxt" => Gauge.quotes κ' q₁

local notation "yy" => Prod.fst (Prod.fst (Prod.fst w))
local notation "ww" => Prod.snd (Prod.fst (Prod.fst w))


/-- The local physical output and the residual operator acting on outer data. -/
structure Revised (τ : Reprice.Task X n) (file : Refill.File F) (vs : Fast.Ranges)
    (p : Fin n → ℤ) (J C : Matrix (Fin n) (Fin n) F)
    (W : (Fin n → F) →ₗ[F] (Fin n → F)) (w : Sparse.Stage F)
    (μ : Fin n → Prop) (Λ : ℤ) (D G : Matrix (Fin n) (Fin n) F) : Prop where
  rated : Normal n w.1.1.1
  source : ∃ γ π' p' M,
    Old.Source τ w.1.1.1 true γ π' p' π' (transport G J) (transport D C) M ∧
    NR15.Radius.Window p p' D Λ ∧ Pulls D M (relabel W G)
  pair : PairMap τ G
  map : GaugeAt τ w.2 G
  rows : w.1.1.1.rows = file.rows
  fresh : Sparse.Listed n file.rows w.1.1.1 w.1.1.2
  size : w.1.1.1.count ≤ 10*n
  count : w.1.1.2.1.1 ≤ 4*file.rows+2
  tinted : Tinted n file.rows w.1.1.1.tape w.1.1.2
  action : ∃ H H', let u := Old.replay τ file H
    let v := Old.replay τ w.1.1.1 H'
    Boundaries u v (rowBits n file.rows) file.count w.1.1.1.count G (checkpoints vs.1) μ Λ ∧
    D = (bill u v w.1.1.1.count (checkpoints vs.1) μ Λ)⁻¹ * G *
      bill u u file.count (checkpoints vs.1) μ Λ

set_option maxHeartbeats 1300000 in
theorem History.revised (h : History τ file vs disp true β π p init J C W w)
    (a : Old.Source τ file true β π p init J C W)
    (u : Normal n file) (j : δ₀ ≤ Λ) (b : ∀ i, ¬ μ i → init i = π i)
    (g : Sparse.Listed n file.rows file vs) (l : Tinted n file.rows file.tape vs) :
    ∃ D G, Revised τ file vs p J C W w μ Λ D G := by
  obtain ⟨form,κ₁,q₂,P₂,D₂,w₁,op,c,f,t,s,g',l',u',rfl⟩ := h.record
  obtain ⟨γ,D,M,y,e,d⟩ := s.outcome a
  let x := emptyPage n file.rows file.root (padAxes (Gauge.charges κ₁ q₂) 0) (Gauge.resume κ₁ q₂)
  have a₁ : Fast.Good x w₁ := g'.good _ _
  obtain ⟨H₁,z⟩ := y.scene a₁.partition
  obtain ⟨n₁,v⟩ := t.posted a c f u j b s g g' l l' (H₁:=H₁) z.flow.rows (z.low rfl)
  refine ⟨D,_,n₁,⟨γ,_,_,M,y,e.widen j,d⟩,s.pair,u',rfl,?_,g'.length,g'.count,
    l',form,H₁,v,?_⟩
  · exact Sparse.listed (y:=x) y.book rfl a₁
  exact v.action rfl rfl (basis_link a y d)

end NR15.Small.Screen.Dual.Forecast.Sprint
