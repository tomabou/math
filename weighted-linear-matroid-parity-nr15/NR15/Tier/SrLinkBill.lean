import NR15.Tier.SrLevy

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


abbrev Vertex (F : Type) := (Paper F × ℕ) × RouteState F

set_option maxHeartbeats 650000 in
theorem paid_link (x : ι → Vertex F)
    (t : ∀ i, Extent (n₀ i) (a₀ i) (x i).1.1.1.1.1)
    (h : ∀ i, Link (n₀ i) (a₀ i) (x i).1.1 (x i).1.2 (x i).2 (v₀ i) (b₀ i)) :
    Paid F x v₀ (fun i => levy (n₀ i) (a₀ i) (b₀ i)) := by
  let T := fun i => levy (n₀ i) (a₀ i) (b₀ i)
  have b : Budget T := fun _ => (area_room _ _).1.trans (levy_le ..)
  have l (i) : (n₀ i:ℝ) ≤ T i := (area_room _ _).2.1.trans (levy_le ..)
  let p : ι → Handle F := fun i => ((x i).1.1.1,(x i).1.2)
  let y := fun i => (x i).2.1
  have s (i) : (p i).file.width = n₀ i := (t i).width
  have w (i) : (y i).1 = (n₀ i,a₀ i) := (h i).size
  have e (i) : (y i).trials.1 ≤ 2*(4*a₀ i+2) :=
    (h i).count.trans_le (by rw [two_mul];exact Nat.add_le_add (t i).blocks (t i).blocks)
  have r := Paid.input (F:=F) (a:=x) (T:=T)
  have m := (r.fst.fst.fst.pair r.fst.snd).seq (paid_draw p b (fun i => by rw [s];exact l i))
  have g := (r.snd.fst.pair m).seq ((paid_engage _).mono (fun i => holds _ _ (w i) _))
  choose v u q using fun i => (h i).runs
  have f := g.seq ((Dual.paid_trace _ _ _ u).mono (fun i => charge _ _ (w i) (e i) _))
  have a (i) : (cols (v i).1.1.1:ℝ) ≤ T i := by
    rw [trace_width (u i)]
    change ((y i).1.1:ℝ) ≤ _
    rw [w]
    exact l i
  exact ((f.seq (paid_resume v b a)).pair f.fst.fst.fst).congr (fun i => (q i).symm)

end NR15.Small.Screen.Dual.Forecast
