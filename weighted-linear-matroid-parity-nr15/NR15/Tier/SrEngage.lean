import NR15.Tier.SrOn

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


abbrev Rect (F : Type) := (Boot F × ℕ) × ℕ

set_option maxHeartbeats 800000 in
theorem paid_engage (x : ι → Boot F) :
    Paid F x (fun i => (x i).1.start (x i).2) (fun i => cost (prepCab (x i))) := by
  let T := fun i => cost (prepCab (x i))
  have b : Budget T := fun _ => Screen.budget _
  have y := Fixed.var (F:=F) (X:=Boot F)
  have p : Fixed F (fun v : Rect F =>
      let b := v.1.1.1
      let d := v.1.1.2
      let u := b.value d.2.1.1
      let t := b.value d.2.1.2
      if v.1.2 = 0 then u (v.2-1) else lit d.2.2 b.board u t (v.1.2-1) (v.2-1)) := by
    circuit
  have q : Fixed F (fun v : Rect F =>
      let b := v.1.1.1
      let d := v.1.1.2
      let u := b.value d.2.1.1
      if v.1.2 = 0 then u (v.2-1) else b.board v.1.2 v.2) := by circuit
  have m := y.fst.fst.snd.inc (.num 1)
  have n := y.fst.fst.fst.inc (.num 1)
  have g := m.payRect n p x b (fun i => limits (prepCab (x i)))
  have j := m.payRect n q x b (fun i => limits (prepCab (x i)))
  have r := y.fst.paid x b
  exact (((paid_load _).pair g).pair r.snd.snd.snd).pair (j.pair r.snd.fst.snd.snd)

theorem paid_resume (x : ι → View F) (b : Budget time)
    (e : ∀ i, (cols (x i).1.1.1:ℝ) ≤ time i) :
    Paid F x (fun i => resume (x i)) time := by
  have h := Fixed.var (F:=F) (X:=View F)
  have v := Fixed.var (F:=F) (X:=View F × ℕ)
  have n : Fixed F (fun x : View F => cols x.1.1.1) := by circuit
  have m : Fixed F (fun x : View F × ℕ => pins x.1.1.1.1 x.2) := by circuit
  have p := n.payTab (.num 0) m x b e
  have q := n.payTab (.int 0) (v.fst.fst.fst.fst.fst.fst.fst.snd.get v.snd) x b e
  have t := h.paid x b
  exact t.fst.fst.fst.fst.fst.fst.fst.fst.pair ((p.pair (q.pair t.snd.snd)).pair
    (t.snd.fst.pair t.fst.snd))

end NR15.Small.Screen.Dual.Forecast
