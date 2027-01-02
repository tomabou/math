import NR15.Tier.WiJoin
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
variable {q' : Fin n → ℤ} {i j : Fin n}


theorem Trail.scale (t : Trail τ file vs π init form₀ k κ q' p G)
    (f : DataAt τ file vs disp init form₀) (e : k ≤ vs.1.1) :
    Scale n file.rows k (zeroInput τ file.rows κ q') := by
  induction t with
  | start _ => exact fresh_order ..
  | move _ v _ _ ih =>
    exact (rise_leg (f.flow.interval e) v (ih (Nat.le_of_succ_le e))).1

local notation "p₀" => packetPile τ (Refill.File.rows file)
theorem Trail.prefix (t : Trail τ file vs π init form₀ k κ q' p G)
    (f : DataAt τ file vs disp init form₀) (e : k ≤ vs.1.1) (b : m ≤ k) :
    ∃ κ₀ q₀ P' D',
      Trail τ file vs π init form₀ m κ₀ q₀ P' D' ∧
      ∀ i, Rise (p₀ κ₀ q₀ i) (p₀ κ q' i)
        ((r₀).tall o₀ i - (r₀).tall (cut vs.1 m) i) := by
  induction t with
  | start t =>
    obtain rfl := Nat.eq_zero_of_le_zero b
    exact ⟨_,_,_,_,.start t,fun i => by rw [sub_self];exact Rise.refl _⟩
  | @move k₁ κ₁ q₁ p₁ G₁ D₁ z₁ t v r w ih =>
    rcases lt_or_eq_of_le b with h|rfl
    · have u := Nat.le_of_succ_le e
      obtain ⟨κ₂,q₂,P₂,D₂,z,a⟩ := ih u (Nat.le_of_lt_succ h)
      refine ⟨_,_,_,_,z,?_⟩
      intro i
      have y := (rise_leg (f.flow.interval e) v (t.scale f u)).2 i
      rw [f.flow.length e] at y
      have b₁ := (a i).trans y
      convert b₁ using 1
      omega
    exact ⟨_,_,_,_,.move t v r w,fun _ => by rw [sub_self];exact Rise.refl _⟩

end NR15.Small.Screen.Dual.Forecast.Sprint
