import NR53.TieLabObserveQuota
import NR53.CountReload
import NR53.ArchiveTail

/-! The initial number of pivots is bounded by the length of the packet. This remains true for the logical state behind the projected program input. -/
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

open Wedge.Spin.Fold
variable {xs : List (Slip F (Fin n))} {b : Slip F (Fin n)}
  {y₀ : Refill.File F} {z₀ : Cabinet F}

theorem local_mass (y : Refill.File F) (c : Mem F) (α : ℤ) (l : ℕ) :
    Collect.mass y.width (Roll.layer (localInput y c α l)) ≤ y.count := by
  refine le_trans (le_of_eq ?_) (Restart.loaded_total y y.count)
  change (∑ i : Fin y.width, Pile.leads (y.towers i.val) i.val (y.heads i.val)) = _
  refine sum_congr rfl (fun i _ => ?_)
  simp only [Refill.File.towers,Refill.File.heads,Refill.File.line,tab_in _ _ i.isLt]

structure Size (n : ℕ) (z : Cabinet F) : Prop where
  count : Collect.mass n (Roll.layer z) ≤ 10*n
  clean : Front.Archive.Clean n (Uncut.thin z).2
  height : ∀ i : Fin n, (piles n z i).2.1 ≤ 10*n

theorem input_size (x : Uncut.thin z = localInput (emptyPage n a labels fees κ) c α l)
    (v : κ.1 ≤ 10*n) : Size n z := by
  let y := emptyPage n a labels fees κ
  refine ⟨?_,?_,?_⟩
  · change Collect.mass n (Roll.layer (Uncut.thin z)) ≤ _
    rw [x]
    exact (local_mass y c α l).trans v
  · rw [x]
    exact fun i _ => (Front.Archive.file_towers y i).1
  intro i
  change (piles n (Uncut.thin z) i).2.1 ≤ _
  rw [x]
  exact (Front.Archive.file_towers y i.val).2.trans v

end NR53.Repair.Actual.Observed
