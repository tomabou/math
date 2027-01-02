import NR15.Tier.SrLaunch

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


theorem paid_draw (x : ι → Handle F) (b : Budget time)
    (e : ∀ i, ((x i).file.width:ℝ) ≤ time i) :
    Paid F x (fun i => draw (x i)) time := by
  have h := Fixed.var (F:=F) (X:=Handle F)
  have r := Fixed.var (F:=F) (X:=Handle F × ℕ)
  have t : Fixed F (fun x : Handle F => x.file.width) := by circuit
  have j := h.snd.inc h.snd
  exact ((fix_clock h).paid x b).pair (((j.pair (j.inc (.num 1))).paid x b).pair
    (t.payTab (.num 0) (fix_group r.fst r.snd) x b e))

abbrev Boot (F : Type) := Canvas F × Header

def prepCab (x : Boot F) := x.1.load (x.1.value x.2.2.1.1) x.2.1.1 x.2.1.2

theorem paid_load (x : ι → Boot F) :
    Paid F x (fun i => prepCab (x i)) (fun i => cost (prepCab (x i))) := by
  let T := fun i => cost (prepCab (x i))
  have b : Budget T := fun _ => Screen.budget _
  have h := Fixed.var (F:=F) (X:=Boot F)
  have y := Fixed.var (F:=F) (X:=Boot F × ℕ)
  have l := h.fst.fst.fst.payTab (.lit 0)
    ((y.fst.fst.snd.snd.snd.snd.get y.fst.snd.snd.fst.fst).get y.snd)
    x b (fun i => (Screen.room (prepCab (x i))).2.1)
  have p : Fixed F (fun z : Boot F × Mem F =>
      let v := z.1.1
      (((((v.1,v.heads,(fun _ _ : ℕ => (0:F)),z.2),v.prices),-z.1.2.1.1,z.1.2.1.2,
        fun _ : ℕ => (0:ℕ)),(0:ℕ),fun _ _ : ℕ => (0:F)),v.cache)) := by circuit
  exact ((h.paid x b).pair l).thenFixed p b

end NR15.Small.Screen.Dual.Forecast
