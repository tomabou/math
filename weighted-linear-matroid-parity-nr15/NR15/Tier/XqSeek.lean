import NR15.Tier.XqTake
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


theorem Trail.seek (t : Trail τ file vs π init form₀ vs.1.1 κ' q₁ p₁ D)
    (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀)
    (f : DataAt τ file vs disp init form₀) (v : Wide n file.tape)
    (u : Record τ file form₀ file.count κ' q₁ p₁ D F₀)
    (b : k ≤ m) (g : m ≤ vs.1.1) :
    ∃ z : Route F n (Fin n), ∃ l,
      Snapshot r₀ z r₂ c₀ o₀ l (cut vs.1 m) κ'.1 π init δ₀ := by
  obtain ⟨κ₁,q₂,P',G',H',w,y,x⟩ := t.pause a c f v u g
  obtain ⟨κ₀,q₀,P₀,D₀,t₀,e⟩ := w.paths f g b
  have g₁ := b.trans g
  have g₂ := f.flow.blocks.mono b g
  obtain ⟨H₀,j⟩ := t₀.edge.recorded a c (f.flow.blocks.upper g₁)
  have z := t₀.anchor a c f v g₁ j
  refine ⟨_,_,x.earlier z g₂ ?_⟩
  intro i r
  have endLen := x.size i r
  have l₁ := z.size i (r.down x.old g₂)
  apply j.view.below y.view (e i)
  rw [← l₁]
  refine le_trans ?_ endLen.le
  omega

end NR15.Small.Screen.Dual.Forecast.Sprint
