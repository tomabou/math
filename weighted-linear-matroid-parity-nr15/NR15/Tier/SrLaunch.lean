import NR15.Tier.SrCachePay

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


theorem paid_prep (x : ι → Sparse.Input F)
    (t : ∀ i, Extent (n₀ i) (a₀ i) (x i).1.1) :
    Paid F x (fun i => prep (x i)) (fun i => allowance (n₀ i) (a₀ i)) := by
  have y := Paid.input (F:=F) (a:=x) (T:=fun i => allowance (n₀ i) (a₀ i))
  exact (y.fst.fst.seq ((Fast.paid_cache _).mono (fun i => (t i).timing))).pair y.fst.snd

set_option maxHeartbeats 650000 in
theorem paid_seed (x : ι → Paper F × Mem ℤ)
    (s : ∀ i, (x i).1.2.1 = (n₀ i,a₀ i))
    (w : ∀ i, (x i).1.1.1.1.1.width = n₀ i)
    (e : ∀ i, total (x i).1 ≤ 4*a₀ i+2) :
    Paid F x (fun i => seed (x i).1 (x i).2) (fun i => allowance (n₀ i) (a₀ i)) := by
  let T := fun i => allowance (n₀ i) (a₀ i)
  have b : Budget T := fun _ => Sparse.enough _ _
  have y := Paid.input (F:=F) (a:=x) (T:=T)
  have d := y.fst.seq (paid_bank _ s w e)
  have g := y.fst.snd.seq ((Sparse.paid_grid _).fst.mono (fun i => by
    rw [s];exact area_le _ _))
  have j : Fixed F (fun x : Paper F × Mem ℤ => (x.1.1.1.1.1.root,x.2,blank F)) := by circuit
  have l : Fixed F (fun _ : Paper F × Mem ℤ => blankCab F) := by circuit
  exact (y.fst.snd.fst.pair ((j.paid x b).pair (g.pair d))).pair (l.paid x b)

end NR15.Small.Screen.Dual.Forecast
