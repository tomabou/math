import NR15.Tier.IgLight
import NR15.Tier.XbPrefix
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


theorem light_leg (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀) (e : k < vs.1.1)
    (f : DataAt τ file vs disp init form₀)
    (t : Trail τ file vs π init form₀ k κ q' P G)
    (u : Light.Balanced (c₀) gate) (i : Fin n)
    (v : Laid τ r₀ o₀ l₀ s₀ file.rows (c₀) κ q' P G z) :
    let κ' := record (Uncut.thin (conclude z))
    let q'' := leafPrice n (Uncut.thin (conclude z))
    Light.amountAt (p₀ κ' q'') (c₀) gate i ≤
      Light.amountAt (p₀ κ q') (c₀) gate i + March.credit file.tape (c₀) gate i o₀ l₀ := by
  let seg : Segment r₀ c₀ o₀ l₀ s₀ := f.flow.interval e
  have m : o₀ + l₀ ≤ file.count := by rw [f.flow.length e];exact f.flow.blocks.upper e
  have run := March.light_conclude a c m seg v t.edge.window u i
  obtain ⟨x,y⟩ := done seg v (t.scale f e.le)
  unfold Laid at v
  obtain ⟨_,b₁⟩ := paths_finish x y v.ground v.depth
  have start₁ : Paths n (p₀ κ q') z i 0 := by
    have rb : Paths n (p₀ κ q') (Uncut.thin z) i 0 := by
      rw [v.run.input]
      exact paths_recode (fun _ => Retained.refl _ _) (fun _ => rfl)
        (fun _ => rfl) (fun _ => ⟨le_rfl,fun _ _ => rfl⟩)
    exact rb.trans (paths_thin z i)
  have depth : TrueDepth (piles n (p₀ κ q') i) := by
    have eq := congrArg (fun z : Cabinet F => piles n z i) v.run.input
    have e : piles n (Uncut.thin z) i = piles n (p₀ κ q') i := eq
    rw [← e]
    exact ⟨(v.init.depth i).head,(v.init.depth i).below⟩
  have r := Light.toll (T:=0) start₁ le_rfl depth (c₀) gate
  have s := Light.toll (T:=0) (b₁ i) le_rfl (v.depth i) (c₀) gate
  rw [Nat.add_zero] at r s
  exact s.trans (run.trans (Nat.add_le_add r le_rfl))

end NR15.Small.Screen.Dual.Forecast.Sprint

