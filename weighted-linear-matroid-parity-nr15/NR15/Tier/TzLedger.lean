import NR15.Tier.TzHint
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


def hours (a e : ℕ) : ℕ :=
  600*(a+4*(4*a+2))*(3*(8*min e (2*a+2))+1) + (4*a+2)

theorem tally {x j e a m u v w : ℕ} (p : w + v ≤ u+2)
    (b : j ≤ 600 * (w+2)*e+1)
    (i : x + 600*u*e ≤ 600*(a+4*m)*e+m) :
    x+j + 600*v*e ≤ 600*(a+4*(m+1))*e+(m+1) := by
  calc
    _ ≤ x + (600*(w+2)*e+1) + 600*v*e := by gcongr
    _ = x + (600*(w+v+2)*e+1) := by ring
    _ ≤ x + (600*(u+4)*e+1) := by gcongr x + (600*?_ * e + 1);omega
    _ = (x+600*u*e)+600*4*e+1 := by ring
    _ ≤ (600*(a+4*m)*e+m)+600*4*e+1 := by gcongr
    _ = _ := by ring

theorem total_le (t : ℕ → ℕ) (f : DataAt τ file vs disp init form₀)
    (e : ∀ k < vs.1.1, t k ≤ 600*(Finset.card (March.deposits
      ((r₀).delay (Postorder.Split.cut vs.1 k) (blockSize vs.1 k)) c₀)+2)*(3*(δ₀).toNat+1)+1) :
    ∑ j ∈ range vs.1.1, t j ≤ hours file.rows (widthDiff π init) := by
  let μ := 3*(δ₀).toNat+1
  have w (k : ℕ) (h : k ≤ vs.1.1) :
      ∑ j ∈ range k, t j + 600*March.classes r₀ c₀ (Postorder.Split.cut vs.1 k)*μ ≤
        600*(file.rows+4*k)*μ+k := by
    induction k with
    | zero =>
      simp only [sum_range_zero,zero_add,mul_zero,add_zero]
      gcongr
      exact March.class_le
    | succ k ih =>
      have l : Segment r₀ c₀ (Postorder.Split.cut vs.1 k) (blockSize vs.1 k)
          (pivotAt n file vs k) := f.flow.interval h
      have p := March.deposits_le l
      rw [f.flow.length h] at p
      rw [sum_range_succ]
      exact tally p (e k h) (ih (Nat.le_of_succ_le h))
  refine (Nat.le_add_right _ _).trans ((w _ le_rfl).trans ?_)
  have h : vs.1.1 ≤ 4*file.rows+2 := f.extent.blocks
  have v : (δ₀).toNat = 8*min (widthDiff π init) (2*file.rows+2) := by
    unfold NR15.Radius.slack; omega
  unfold μ hours
  rw [v]
  gcongr

end NR15.Small.Screen.Dual.Forecast.Sprint
