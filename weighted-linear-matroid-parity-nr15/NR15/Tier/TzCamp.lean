import NR15.Tier.TzHint
import NR15.Tier.SrTour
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


abbrev Camp (F : Type) := RouteState F × Vault.Library F
def begin (w : Paper F) (v : Mem ℤ) : Camp F :=
  (seed w v,Vault.emptyLib F w.2.1.1 w.2.1.2)

structure Leg (n a : ℕ) (w : Paper F) (k : ℕ) (x y : Camp F) (b : ℕ) : Prop where
  size : x.1.1.1 = (n,a)
  count : x.1.1.trials.1 = total w + total w
  width : Vault.extent x.2 = n
  endpoint : y.1.1.1 = (n,a)
  steps : ∃ lib v, March.Trace
      (Vault.pack x.2 (x.1.1.start (draw (w.1,k))),hint (w.1,k))
      (Vault.pack lib v,hint (w.1,k)) b ∧
    y = ((resume v,v.1.1.1),lib)

def Layer (τ : Reprice.Task X n) (file : Refill.File F) (vs : Fast.Ranges) (disp : Display F)
    (π init : Fin n → ℤ) (form₀ : Form F (Fin n → F)) (k : ℕ) (b : Camp F) :=
  ∃ κ q p G, Picture τ (Old.replay τ file form₀) file.rows (rowBits n file.rows) init (Postorder.Split.cut vs.1 k) κ q p G
      (vs.1.1 + vs.1.1) (vector n file vs disp k) b.1.1 ∧
    Scale n file.rows k (zeroInput τ file.rows κ q) ∧
    March.Sync n file.rows b.2 b.1.1 ∧
    Window ((Old.replay τ file form₀).price (Postorder.Split.cut vs.1 k)) p G
      (slack file.rows π init) ∧
    (0 < k → ∃ z, Terminal.Licensed n file.rows z ∧ b.1.2 = Uncut.thin z ∧
      Vault.Good n file.rows b.2 z.2 ∧ κ = record (Uncut.thin z) ∧
      q = leafPrice n (Uncut.thin z) ∧ p = evalAt n (Uncut.thin z).1.1.1.2 ∧
      ∃ o l s κ' π' p' G' z', Laid τ (Old.replay τ file form₀) o l s file.rows
        (rowBits n file.rows) κ' π' p' G' z' ∧ z = conclude z')

theorem initial_window (e : Old.Source τ file r β π p init J C W)
    (h : ∀ i, init i ≤ π i + 8) :
    Window ((r₀).price 0) init (1 : Matrix (Fin n) (Fin n) F) δ₀ := by
  have z : (r₀).price 0 = π := funext fun i => (e.cost i).symm
  rw [z]
  have l := slack_nonneg file.rows π init
  have f (i j : Fin n) (a : (1:Matrix (Fin n) (Fin n) F) i j ≠ 0) : i = j :=
    by_contra fun g => a (Matrix.one_apply_ne g)
  refine ⟨isUnit_one,?_,?_⟩
  · intro i j a
    rw [f _ _ a]
    exact (e.rise j).trans (le_add_of_nonneg_right l)
  rw [inv_one]
  intro i j a
  rw [f _ _ a]
  by_cases g : π j = init j
  · rw [g];exact le_add_of_nonneg_right l
  have d : 0 < widthDiff π init := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,g⟩⟩
  have := h j
  unfold NR15.Radius.slack
  omega

theorem start (e : Old.Source τ file r β π p init J C W)
    (s : Scene τ file r β p init J C W vs.1 form₀) (f : DataAt τ file vs disp init form₀)
    (h : ∀ i, init i ≤ π i + 8) :
    Layer τ file vs disp π init form₀ 0 (begin w₀ (padAxes init 0)) := by
  unfold Layer
  rw [f.flow.blocks.zero]
  refine ⟨_,_,_,_,prepare_ok f (Terminal.source_point e s),fresh_order ..,
    ?_,initial_window (form₀:=form₀) e h,fun t => (Nat.not_lt_zero _ t).elim⟩
  constructor
  · change Vault.Good _ _ (Vault.emptyLib F disp.1.1 disp.1.2) (blank F)
    rw [f.raw.size]
    exact Vault.good_empty (fun _ _ => rfl) (fun _ _ => rfl)
  exact TwinTree.Tight.blank (fun _ => rfl)

end NR15.Small.Screen.Dual.Forecast.Sprint
