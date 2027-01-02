import NR15.Tier.XgPattern
import NR15.Tier.XfLink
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


theorem moved (u : Record τ file form₀ o κ q' P G H₀)
    (t : Record τ file form₀ (o+l) κ' q₁ p₁ D F₀)
    (q : Segment r₀ c₀ o l s)
    (h : Synchronous r₀ r₁ c₀ o κ.1 π init)
    (e : Report r₀ r₂ c₀ (o+l) κ'.1 π init)
    (w : ∀ i, Paths n (z₀' κ q') (z₀' κ' q₁) i ((r₀).tall (o+l) i - (r₀).tall o i)) :
    Synchronous r₀ r₂ c₀ (o+l) κ'.1 π init := by
  apply h.next e q
  intro j m₀
  have x := e.size j m₀
  have y := h.size j (m₀.down e.old (Nat.le_add_right o l))
  have v : (r₁).tall κ.1 j + ((r₀).tall (o+l) j - (r₀).tall o j) ≤ (r₂).tall κ'.1 j := by
    omega
  exact u.view.below t.view (w j) v

theorem Trail.sync (t : Trail τ file vs π init form₀ k κ q' P G)
    (a : Old.Source τ file r β π p init J C W)
    (c : Old.Scene τ file r β p init J C W vs.1 form₀)
    (f : DataAt τ file vs disp init form₀) (v : Wide n file.tape)
    (g : k ≤ vs.1.1) (u : Record τ file form₀ o₀ κ q' P G H₀) :
    Synchronous r₀ r₁ c₀ o₀ κ.1 π init := by
  induction t generalizing H₀ with
  | start e =>
    refine ⟨u.report a c (by rw [f.flow.blocks.zero];omega) v e,?_⟩
    intro i b j y
    rw [f.flow.blocks.zero] at y
    exact (Nat.not_lt_zero _ y).elim
  | @move k₁ κ₁ q₂ p₂ G₁ D₁ z₁ t h b w ih =>
    have d := f.flow.blocks.upper g
    have v₁ := (f.flow.blocks.step _ g).le.trans d
    obtain ⟨H',j⟩ := t.edge.recorded a c v₁
    have h₁ := ih (Nat.le_of_succ_le g) j
    have v₂ := u.report a c d v w
    rw [← f.flow.length g] at u v₂ ⊢
    exact moved j u (f.flow.interval g) h₁ v₂
      (paths_leg (f.flow.interval g) h (t.scale f (Nat.le_of_succ_le g))).2

end NR15.Small.Screen.Dual.Forecast.Sprint
