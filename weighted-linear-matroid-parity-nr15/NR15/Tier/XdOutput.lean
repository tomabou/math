import NR15.Tier.XdView
import NR15.Tier.XbPrefix
import NR15.Tier.WjWhole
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


theorem Edge.projected (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀) (b : o ≤ file.count)
    (u : ChildrenAt τ ((r₀).owner o) file.rows κ β' ((r₀).contact o)
      G M ((r₀).basis o) q' P ((r₀).price o) c₀) :
    Old.Source τ y₁ false β' q' P q' (onChildren ((r₀).owner o) J)
      (onChildren ((r₀).owner o) (Repair.transport G ((r₀).contact o))) M := by
  obtain ⟨_,_,A,s⟩ := take_prior a b form₀
  obtain ⟨J',v⟩ := u.book
  have h := old_chart s c b u
  rw [forestForm,show A.trans (pairing Contacts.emptyForm) = A by ext x;exact Contacts.empty _,
    s.same_change,← v.chart] at h
  refine ⟨h.symm ▸ v,u.rows,?_,u.toll,u.signs,?_,fun i => le_rfl⟩
  · intro i
    change q' i = padAxes q' 0 i.val
    simp [padAxes,i.isLt]
  intro i j y
  apply a.side
  by_cases k : (r₀).owner o i = (r₀).owner o j
  · rwa [onChildren_same k] at y
  exact absurd (onChildren_diff k) y

theorem packet_mounted : Mounted n y₁ (z₀' κ q') := by
  have h : (y₁).width = n := rfl
  constructor
  · intro i
    change (y₁).towers i.val = _
    rw [Refill.File.towers,h,tab_in _ _ i.isLt,Refill.File.line,h,tab_in _ _ i.isLt]
    rfl
  intro i
  change (y₁).heads i.val = _
  rw [Refill.File.heads,h,tab_in _ _ i.isLt,Refill.File.line,h,tab_in _ _ i.isLt]

structure Record (τ : Reprice.Task X n) (file : Refill.File F)
    (form₀ : Form F (Fin n → F)) (o : ℕ) (κ : Replace.Packet F)
    (q' P : Fin n → ℤ) (G : Matrix (Fin n) (Fin n) F)
    (H₀ : Form F (Fin n → F)) : Prop where
  view : ViewOf (Recording.label τ) (emptyPage n file.rows (stamp τ) (padAxes q' 0) κ) H₀ (rowBits n file.rows) ((zeroInput τ file.rows) κ q')
  leaf : ((Old.replay τ (emptyPage n file.rows (stamp τ) (padAxes q' 0) κ) H₀)).price 0 = q'
  endp : ((Old.replay τ (emptyPage n file.rows (stamp τ) (padAxes q' 0) κ) H₀)).price κ.1 = P
  keep : Carries (((Old.replay τ file form₀)).price o) (((Old.replay τ (emptyPage n file.rows (stamp τ) (padAxes q' 0) κ) H₀)).price κ.1) G
  internal : Internal (((Old.replay τ file form₀)).owner o) G
  unit : IsUnit G
  sides : Internal (rowBits n file.rows) G
  pulls : Pulls G (((Old.replay τ (emptyPage n file.rows (stamp τ) (padAxes q' 0) κ) H₀)).basis κ.1) (((Old.replay τ file form₀)).basis o)

theorem Edge.recorded (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀) (b : o ≤ file.count)
    (e : Edge τ file π init form₀ o κ q' P G) :
    ∃ H, Record τ file form₀ o κ q' P G H := by
  obtain ⟨β',M,u⟩ := e.point.table
  obtain ⟨H,x,z,d,f,_⟩ := viewed (Edge.projected a c b u) packet_mounted
  exact ⟨_,x,z,d,d.symm ▸ u.price,u.split,u.unit,u.sides,f.symm ▸ u.link⟩

end NR15.Small.Screen.Dual.Forecast.Sprint
