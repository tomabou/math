import NR53.TieLabObserveLeaves
import NR53.PageSparseBill

/-! Build the complete bare job with a fresh row mask and empty selected set. Only a single tabulation over the ground axes is needed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Observed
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

abbrev Feed (F : Type) := ℕ × ℕ × Reduce.Peel.State F

theorem paid_bare (n a : ι → ℕ) (w : ι → Reduce.Peel.State F)
    (b : Budget time) (m : ∀ i, (n i:ℝ) ≤ time i) :
    Paid F (fun i => (n i,a i,Reduce.Peel.projected (w i)))
      (fun i => Postorder.Split.Pages.Compressed.thin (request (n i) (a i) (w i))) time := by
  let y : ι → Feed F := fun i => (n i,a i,Reduce.Peel.projected (w i))
  have u := Fixed.var (F:=F) (X:=Feed F)
  have v := Fixed.var (F:=F) (X:=Feed F × ℕ)
  have r : Paid F y (fun i => Retie.lit (n i) (a i)) time :=
    u.fst.payTab (.bit false) (v.snd.lt v.fst.snd.fst) y b m
  have f : Fixed F (fun x : Feed F => Retie.job x.1 x.2.2.1 x.2.2.2.2) := by
    have k := u.snd.snd.fst
    exact (k.fst.pair ((u.fst.pair k.snd.fst.snd).pair k.snd.snd)).pair
      (u.snd.snd.snd.snd.pair ((Fixed.bit false).empty.pair (Fixed.lit 0).empty.empty))
  exact r.pair (f.paid y b)

theorem row_count (u : a ≤ n) : (Bands.rowSet n (Retie.lit n a)).card = a := by
  have e : Bands.rowSet n (Retie.lit n a) = small n a := by
    ext i
    simp [Bands.rowSet,Retie.lit,small]
  rw [e,small_card u]

def next (n : ℕ) (w : Reduce.Peel.State F) : Reduce.Peel.State F :=
  (Gauge.renewed n w,w.2)

def price (δ : ℝ) (n a : ℕ) (z : Cabinet F) (w : Reduce.Peel.State F) :=
  archiveBill δ (request n a w) 0 (Roll.depth (Roll.layer z))

theorem paid_next (s : ∀ i, Allowed (n₀ i) (a₀ i) (Z i) (Z₀ i))
    (h : 0 < δ) (b : Budget time) (m : ∀ i, (n₀ i:ℝ) ≤ time i)
    (r : ∀ i, price δ (n₀ i) (a₀ i) (Z i) (Z₀ i) ≤ time i) :
    Paid F (fun i => ((n₀ i,a₀ i,Reduce.Peel.projected (Z₀ i)),(Uncut.thin (Z i)).2))
      (fun i => next (n₀ i) (Z₀ i)) time := by
  let w := fun i => request (n₀ i) (a₀ i) (Z₀ i)
  have c := paid_from_piles h w (fun _ => []) (fun i => (s i).valid)
    (fun i => (Uncut.thin (Z i)).2) (fun i => Roll.depth (Roll.layer (Z i)))
    (fun i => (s i).uses) (fun i => (s i).bound)
  have y := Paid.input (F:=F)
    (a:=fun i => ((n₀ i,a₀ i,Reduce.Peel.projected (Z₀ i)),(Uncut.thin (Z i)).2)) (T:=time)
  have v := ((y.fst.seq (paid_bare n₀ a₀ Z₀ b m)).pair y.snd).seq (c.mono r)
  exact v.fst.pair y.fst.snd.snd.snd

end NR53.Repair.Actual.Observed
