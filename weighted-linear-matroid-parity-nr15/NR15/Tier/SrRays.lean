import NR15.Tier.SrDeliver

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

theorem paid_lift (x : ι → Handle F × Mem F) (b : Budget time)
    (e : ∀ i, ((x i).1.index:ℝ)*areaCost (x i).1.file.width 0 ≤ time i) :
    Paid F x (fun i => let h := (x i).1
      lift h.file.width (h.file,h.spans) h.index (x i).2) time := by
  have h : Fixed F (fun u : Handle F × Mem F =>
      (((u.1.file,u.1.spans),false,u.1.index), narrow u.1.file.width u.2)) := by circuit
  exact (h.paid x b).seq (pay_pass _ (fun i => rfl) b e).snd.snd

abbrev Job (F : Type) := Handle F × Draft F

theorem price_pos (n a : ℕ) : 1 ≤ price n a :=
  (area_room _ _).1.trans (cost_base _ _)

theorem paid_rays (x : ι → Job F) (b : Budget time)
    (e : ∀ i, ((x i).1.index:ℝ)*areaCost (x i).1.file.width 0 ≤ time i)
    (l : ∀ i, ((x i).1.file.width:ℝ) ≤ time i) :
    Paid F x (fun i => let h := (x i).1
      let g := lift h.file.width (h.file,h.spans) h.index
      (g (source h),g (delay h (x i).2.1))) time := by
  have h := Fixed.var (F:=F) (X:=Job F)
  have v := Fixed.var (F:=F) (X:=Job F × ℕ)
  have w : Fixed F (fun x : Job F => x.1.file.width) := by circuit
  have a := w.payTab (.lit 0) (fix_column v.fst.fst v.snd) x b l
  have c := w.payTab (.lit 0) (fix_late v.fst.fst v.fst.snd.fst v.snd) x b l
  have t := h.fst.paid x b
  exact ((t.pair a).seq (paid_lift _ b e)).pair ((t.pair c).seq (paid_lift _ b e))

end NR15.Small.Screen.Dual.Forecast
