import NR15.Tier.SrEnd

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Terminal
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


open Postorder.Split Contacts.Remap Branched.Refill

theorem final_pay (s : ∀ i, Licensed (n₀ i) (a₀ i) (Z i)) (labels peers : ι → Mem ℕ) :
    Paid F (fun i => (labels i,peers i,Uncut.thin (Z i)))
      (fun i => dispatch (n₀ i) (a₀ i) (labels i) (peers i) (Z i))
      (fun i => rate (n₀ i) (a₀ i)) := by
  let T := fun i => rate (n₀ i) (a₀ i)
  have b : Budget T := fun _ => rate_pos _ _
  have m (i) : (n₀ i:ℝ) ≤ T i :=
    (le_add_of_nonneg_right zero_le_one).trans (rate_room _ _)
  have p := Paid.input (F:=F) (a:=fun i => (labels i,peers i,Uncut.thin (Z i))) (T:=T)
  have n := p.snd.snd.fst.fst.fst.fst.fst.fst.congr (fun i => (s i).start.count)
  have l := (n.pair p.snd.fst).seq (Sparse.paid_pairInit F _ b m)
  have out := (p.fst.pair p.snd.snd).seq (post_bill s labels)
  exact out.fst.pair ((n.pair (l.pair out.snd)).seq (Sparse.paid_combine _ b m))

end NR15.Small.Screen.Dual.Terminal

