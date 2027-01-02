import NR15.Tier.SrRays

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


theorem paid_next (x : ι → Job F)
    (s : ∀ i, (x i).2.1.1 = (n₀ i,a₀ i))
    (w : ∀ i, (x i).1.file.width = n₀ i)
    (e : ∀ i, (x i).1.index ≤ 4*a₀ i+2) :
    Paid F x (fun i => next (x i).1 (x i).2) (fun i => price (n₀ i) (a₀ i)) := by
  let T := fun i => price (n₀ i) (a₀ i)
  have b : Budget T := fun _ => price_pos _ _
  have g : Fixed F (fun x : Job F =>
      (((x.1.file,x.1.spans),true,x.1.index),x.2.1)) := by circuit
  have l := paid_rays x b (fun i => by rw [w];exact lift_cost _ (e i))
    (fun i => by rw [w];exact (area_room _ _).2.1.trans (cost_base _ _))
  have y := (g.paid x b).seq ((pay_move _ (fun i => (w i).trans (congrArg Prod.fst (s i)).symm)).mono
    (fun i => by dsimp only;rw [s];exact cost_base _ _))
  have r := Paid.input (F:=F) (a:=x) (T:=T)
  have f : Fixed F (fun p : Job F × Mem F × Mem F =>
      let k := p.1.1.index
      store (store p.1.2.2 (k+k) p.2.1) (k+k+1) p.2.2) := by circuit
  exact y.pair ((r.pair l).thenFixed f b)

theorem price_sum (n a : ℕ) {m : ℕ} (e : m ≤ 4*a+2) :
    (m:ℝ)*price n a ≤ 6*allowance n a := by
  rw [price,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Sparse.count_le n a e) (by norm_num)

end NR15.Small.Screen.Dual.Forecast
