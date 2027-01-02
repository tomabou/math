import NR15.Tier.SrWhole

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


theorem rate_le (n a b : ℕ) : Observed.rate n a ≤ fuel n a b :=
  (le_mul_of_one_le_left (zero_le_one.trans (rate_pos _ _)) (show (1:ℝ) ≤ 20 by norm_num)).trans
    (allowance_le ..)

theorem paid_entry (x : ι → Sparse.Input F)
    (s : ∀ i, (x i).1.2.1 = (n₀ i,a₀ i)) (b : Budget time) (l : ∀ i, (n₀ i:ℝ) ≤ time i) :
    Paid F x (fun i => Sparse.Input.entry (n₀ i) (a₀ i) (x i)) time := by
  have y := Paid.input (F:=F) (a:=x) (T:=time)
  have m := y.fst.snd.fst.congr s
  have r := y.fst.fst.fst.snd
  have t := (m.fst.pair y.snd.snd).seq (Observed.pay_copy n₀ (fun i => (x i).2.2) b l)
  exact ((m.pair (r.pair t)).seq (Observed.paid_initial n₀ a₀
    (fun i => (x i).file.root) (fun i => Gauge.rawFee (n₀ i) (x i).2.2) b l)).pair
    ((m.fst.pair y.snd.fst).seq (paid_pairInit _ _ b l))

set_option maxHeartbeats 900000 in
theorem paid_tour (x : ι → Sparse.Input F)
    (s : ∀ i, Tour (n₀ i) (a₀ i) (x i) (u₀ i) (b₀ i)) :
    Paid F x u₀ (fun i => fuel (n₀ i) (a₀ i) (b₀ i)) := by
  let T := fun i => fuel (n₀ i) (a₀ i) (b₀ i)
  have b : Budget T := fun _ => fuel_pos ..
  have l (i) : (n₀ i:ℝ) ≤ T i :=
    (area_room _ _).2.1.trans ((area_le _ _).trans (allowance_le ..))
  choose u t r h m q using fun i => (s i).path
  have y := Paid.input (F:=F) (a:=x) (T:=T)
  have v := paid_path x (fun i => (s i).shape) (fun i => (s i).size) r h m
  have f : Fixed F (fun x : Sparse.Input F => decide (x.limit = 0)) := by circuit
  apply Paid.test (p:=fun i => (x i).limit = 0) b (f.paid x b)
  · refine ((paid_entry x (fun i => (s i).size) b l).pull Subtype.val).congr ?_
    intro i
    exact ((q i).resolve_right (fun a => Nat.ne_of_gt a.1 i.property)).2.symm
  let E := {i // (x i).limit ≠ 0}
  choose z e p g using fun i : E => ((q i).resolve_left (fun a => i.property a.1)).2
  have a := ((y.fst.fst.fst.snd.pair (y.snd.fst.pair v.snd)).pull (fun i : E => i.val)).congr
    (fun i => congrArg (fun y => ((x i).file.root,(x i).2.1,y)) (p i))
  exact (a.seq ((Terminal.final_pay e _ _).mono (fun i => rate_le ..))).congr
    (fun i => (g i).symm)

end NR15.Small.Screen.Dual.Forecast
