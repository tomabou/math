import NR15.Tier.WhStart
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


variable {b₁ : Camp F}
local notation "billed" => 600*(Finset.card (March.deposits d₀ c₀)+2)*(3*Int.toNat δ₀+1)+1

theorem journal_onward (source : Old.Source τ file r β π p init J C W)
    (scene : Scene τ file r β p init J C W vs.1 form₀)
    (h : ∀ i, init i ≤ π i + 8)
    (f : DataAt τ file vs disp init form₀) (e : k < vs.1.1)
    (x : Journal τ file vs disp π init form₀ k b₁) :
    ∃ d j, Leg n file.rows w₀ k b₁ d j ∧ Journal τ file vs disp π init form₀ (k+1) d ∧
      j ≤ billed := by
  obtain ⟨_,_,_,_,a,u,sync,w,tr,_⟩ := x
  have leg : Segment r₀ c₀ o₀ l₀ s₀ := f.flow.interval e
  have good : March.Valid τ file π init form₀ o₀ l₀ :=
    ⟨⟨_,_,_,_,_,_,_,source,scene⟩, by rw [f.flow.length e]; exact f.flow.blocks.upper e,h⟩
  obtain ⟨z,L,v,lib,t,q,b,g,j,limit,win,s₁⟩ :=
    March.sweep good leg (hint_ok f e) a (plan f e) sync u w
  obtain ⟨a',u'⟩ := Dual.transfer leg a.math q u b g (move f e)
  have x' := (Dual.done leg q u).1
  have tr₁ := exact_conclude source scene good.bound leg q b w tr.edge.exactAt
  rw [f.flow.length e] at a' win tr₁
  refine ⟨((resume v,v.1.1.1),lib),t,⟨a.core.shape,a.trials,sync.data.size,a'.core.shape,lib,v,j,rfl⟩,
    ⟨_,_,_,_,a',u',s₁,win,.move tr q b ⟨a'.math,win,tr₁⟩,?_⟩,limit⟩
  intro _
  refine ⟨_,allowed leg q u b (e.trans_le f.extent.blocks),g.current.thin_eq,?_,rfl,rfl,rfl,
    _,_,_,_,_,_,_,_,q,rfl⟩
  have d : Vault.Good n file.rows lib v.2.2 := s₁.data
  rw [g.copied,x'.width,x'.height] at d
  exact d.same (fun i h => (March.cap_same n file.rows (conclude z) i h).symm)

end NR15.Small.Screen.Dual.Forecast.Sprint

