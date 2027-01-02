import NR15.Tier.IhLight
import NR15.Tier.IiLight
import NR15.Tier.XdOutput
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



local notation "p₀" => zeroInput τ (Refill.File.rows file)

open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable {gate : Set (Fin n) → Bool → Prop}


open NR53.Repair.Actual.Middle.Veil NR15.Flag NR15.Root
local notation "y₁" => emptyPage n (Refill.File.rows file) (stamp τ) (padAxes q' 0) κ

theorem lamp_mounted (a : Mounted n y₀ z) (q : Match.Straight n color y₀.tape) :
    Charted n y₀.tape color z := by
  refine ⟨q,fun i => ?_⟩
  rw [a.stack,a.head]
  have p := a.name (i:=i) (k:=0)
  rw [p]
  have u := Glass.Slots.book y₀ i.val
  exact ⟨u.size,rfl,u.empty,u.top,u.length,u.delta⟩

theorem Trail.chart (t : Trail τ file vs π init form₀ k κ q' P G) :
    Charted n κ (c₀) (p₀ κ q') := by
  obtain ⟨γ,M,u⟩ := t.edge.point.table
  obtain ⟨_,e⟩ := u.book
  obtain ⟨_,_,_,g,_⟩ := e.saved
  have r : Match.Straight n (c₀) κ := (Needles.ordinary g e.size).1
  exact lamp_mounted (y₀:=y₁) packet_mounted r

theorem Trail.light (t : Trail τ file vs π init form₀ k κ q' P G)
    (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀)
    (f : DataAt τ file vs disp init form₀)
    (u : Light.Balanced (c₀) gate) (i : Fin n) (e : k ≤ vs.1.1) :
    Light.amountAt (p₀ κ q') (c₀) gate i ≤ March.credit file.tape (c₀) gate i 0 o₀ := by
  induction t with
  | start t =>
    rw [Light.amount_charted (Trail.chart (.start t)),amount]
    change (∑ k ∈ range 0, _) ≤ _
    rw [sum_range_zero]
    exact Nat.zero_le _
  | @move k₁ κ₁ q₁ p₁ G₁ D₁ z₁ t v r w ih =>
    have g := light_leg a c e f t u i v
    refine g.trans ?_
    rw [← f.flow.length e,March.credit_add,Nat.zero_add]
    exact Nat.add_le_add (ih (Nat.le_of_succ_le e)) le_rfl

theorem Trail.prepared (t : Trail τ file vs π init form₀ vs.1.1 κ q' P G)
    (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀)
    (f : DataAt τ file vs disp init form₀)
    (u : Light.Balanced (c₀) gate) (i : Fin n) :
    amount n κ (c₀) gate i ≤ amount n file.tape (c₀) gate i := by
  have b := t.light a c f u i le_rfl
  rw [Light.amount_charted t.chart,f.flow.blocks.last] at b
  simpa only [March.credit,amount,Refill.File.count,Nat.zero_add] using b

end NR15.Small.Screen.Dual.Forecast.Sprint
