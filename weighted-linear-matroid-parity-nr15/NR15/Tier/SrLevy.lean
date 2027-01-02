import NR15.Tier.SrEngage

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Forecast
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


variable {i₀ : ι → ℕ} {h₀ : ι → Handle F} {w₁ : ι → Paper F}
  {x₀ : ι → Sparse.Input F} {v₀ : ι → RouteState F}
  {u₀ : ι → Sparse.Stage F} {y₁ : ι → Display F}
  {d₀ : ι → Header} {z₁ : ι → Canvas F} {r₁ : ι → Dual.View F}


def levy (n a b : ℕ) := ((b:ℝ)+1)*(10*areaCost n a)

theorem levy_le (n a b : ℕ) : areaCost n a ≤ levy n a b := by
  have h := zero_le_one.trans (area_room n a).1
  exact (le_mul_of_one_le_left h (show (1:ℝ) ≤ 10 by norm_num)).trans
    (le_mul_of_one_le_left (by positivity) (by simp))

theorem trace_width {s v : View F} (h : Dual.Trace s v m) :
    cols v.1.1.1 = cols s.1.1.1 := by
  induction h with
  | stop => rfl
  | go _ _ _ _ _ ih => exact ih

theorem holds (x : Canvas F) (d : Header) (u : x.1 = (n,a)) (b : ℕ) :
    cost (prepCab (x,d)) ≤ levy n a b := by
  change ((x.1.2:ℝ)+1)*((x.1.1:ℝ)+1) ≤ _
  rw [u,mul_comm]
  exact levy_le _ _ _

theorem charge (x : Canvas F) (d : Header) (u : x.1 = (n,a))
    (e : x.trials.1 ≤ 2*(4*a+2)) (b : ℕ) :
    Dual.expense (x.start d) b ≤ levy n a b := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change ((x.1.2:ℝ)+1)*((x.1.1:ℝ)+1) + ((x.trials.1:ℝ)+1)*((x.1.1:ℝ)+1) ≤ _
  rw [u,← add_mul,areaCost,mul_comm ((n:ℝ)+1),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have v := (Nat.cast_le (α:=ℝ)).mpr e
  push_cast at v
  dsimp only
  linarith

end NR15.Small.Screen.Dual.Forecast
