import NR15.Tier.XqFrame
import NR15.Tier.XpJoin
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


theorem Trail.anchor (t : Trail τ file vs π init form₀ k κ q' P G)
    (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀)
    (f : DataAt τ file vs disp init form₀) (v : Wide n file.tape)
    (g : k ≤ vs.1.1) (u : Record τ file form₀ o₀ κ q' P G H₀) :
    Anchor r₀ r₁ c₀ o₀ κ.1 π init :=
  ⟨t.sync a c f v g u,rfl,_,u.keep,u.pulls⟩

theorem Trail.pause (t : Trail τ file vs π init form₀ vs.1.1 κ' q₁ p₁ D)
    (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀)
    (f : DataAt τ file vs disp init form₀) (v : Wide n file.tape)
    (u : Record τ file form₀ file.count κ' q₁ p₁ D F₀) (g : k ≤ vs.1.1) :
    ∃ κ q' P G H₀, Trail τ file vs π init form₀ k κ q' P G ∧
      Record τ file form₀ o₀ κ q' P G H₀ ∧
      Snapshot r₀ (Old.replay τ (emptyPage n file.rows (stamp τ) (padAxes q' 0) κ) H₀)
        r₂ c₀ o₀ κ.1 o₀ κ'.1 π init δ₀ := by
  obtain ⟨κ,q',P,G,w,e⟩ := t.stable f le_rfl g
  obtain ⟨H₀,j⟩ := w.edge.recorded a c (f.flow.blocks.upper g)
  have y := t.edge
  rw [f.flow.blocks.last] at y e
  refine ⟨κ,q',P,G,H₀,w,j,w.anchor a c f v g j,?_,?_⟩
  · intro i _ h _ h₁
    have p₀ := y.close a c v i
    have endLen : (r₂).tall κ'.1 i = spanAt κ' i.val :=
      final_length _ y₂ F₀ i
    apply j.view.below u.view (e i).1
    change _ ≤ (r₂).tall κ'.1 i
    omega
  intro i _ h
  rw [j.leaf,u.leaf]
  have := y.close a c v i
  exact (e i).2 (by omega)

end NR15.Small.Screen.Dual.Forecast.Sprint
