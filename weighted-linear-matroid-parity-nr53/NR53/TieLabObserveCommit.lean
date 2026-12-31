import NR53.TieLabObserveStart
import NR53.WideLabSupported

/-! Every permitted local launch supplies the complete directory required for an unbounded-width move. -/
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
open Postorder.Split Contacts.Remap Branched.Refill
variable {cuts : Postorder.Split.Table} {i j k o : ℕ} {pos : Mem ℕ}
  {sites : ι → Postorder.Split.Table} {p₀ : ι → Mem ℕ} {packets : ι → Replace.Packet F}
  {vs : Fast.Ranges}
variable {labels₀ : ι → Mem ℕ} {fees₀ : ι → Mem ℤ} {vs₀ : ι → Fast.Ranges}
  {c₀ : ι → Mem F} {α₀ : ι → ℤ} {args : ι → Fast.Input F} {dim : ι → ℕ}
  {J₀ : Type} {h : ι → J₀}
open Phys.Uncut
variable {e : ℕ}
open Phys.Uncut.Timeline.Track
variable {w : Call F} {X₀ : ι → Call F} {issuer : Issuer F}

theorem Permitted.supported (b : Permitted n a w z) :
    Wide.Supported n z (seed w) (allot a) (allot n) := by
  obtain ⟨labels,fees,κ,m,i⟩ := b.indexed
  let u := emptyPage n a labels fees κ
  let c := w.1.2.1
  let α := w.1.2.2.1
  let l := w.1.2.2.2
  have t : Uncut.thin z = localInput u c α l := by
    rw [b.input]
    change localInput w.1.1.1 c α l = _
    rw [m]
  have e := input_size t i.length
  have f : seed w = Fast.Frozen.projected (Fast.cache u w.1.1.2) := by
    change Fast.Frozen.projected (Fast.cache w.1.1.1 w.1.1.2) = _
    rw [m]
  rw [f]
  refine ⟨e.clean,e.count.trans (by unfold allot;omega),i.sparse t,?_,i.space labels fees⟩
  have g : Uncut.thin (localInput u c α l) = localInput u c α l :=
    skim_input n a labels fees κ (fun _ _ _ => 0) c α l
  rw [t,← g]
  exact Front.Archive.Wide.Primitive.of_projected (i.good labels fees) n

def tariff (e n a : ℕ) := rate n a * (logFactor (allot n):ℝ)^e

theorem rate_le_tariff (e n a : ℕ) : rate n a ≤ tariff e n a := by
  exact le_mul_of_one_le_right (zero_le_one.trans (rate_pos _ _))
    (one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _)))

theorem width_price (u : δ ≤ 1/2) (n a e : ℕ) :
    Wide.price δ e (allot a) (allot n) ≤ 8000*tariff e n a := by
  have h : (allot a:ℝ)^(3/2+δ) ≤ (allot a:ℝ)^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr (by unfold allot;omega)) (by linarith)
  rw [Wide.price,tariff,← mul_assoc]
  refine mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_) (by positivity)
  unfold allot rate
  push_cast
  rw [← sub_nonneg];ring_nf;positivity

/-! A complete deterministic call from the local request to the normalized successor, with no assumptions on the ratio of column count to row count. -/
set_option maxHeartbeats 900000 in
theorem commit
    (v : Wide.Service issuer δ (Wide.price δ e) logFactor)
    (d : 0 < δ) (u : δ ≤ 1/2)
    (s : ∀ i, Permitted (n₀ i) (a₀ i) (X₀ i) (Z i)) :
    Paced F X₀ (fun i => step (n₀ i) (a₀ i) (X₀ i) (Z i))
      (fun i => tariff e (n₀ i) (a₀ i)) (fun i => logFactor (allot (n₀ i))) := by
  let T := fun i => tariff e (n₀ i) (a₀ i)
  let Q := fun i => logFactor (allot (n₀ i))
  obtain ⟨g,f,h⟩ := v.commit d (fun i => (s i).ready)
    (fun i => (s i).padding) (fun i => (s i).supported) (fun _ => le_rfl)
  choose J root y using h
  have t := (paced_launch s).mono (U:=T) (fun _ => rate_le_tariff ..)
  have r := t.seq (f.grow 8000 (fun i => by rw [Nat.cast_ofNat];exact width_price u _ _ _))
  have x := Paced.input (F:=F) (a:=X₀) (T:=T) (Q:=Q)
  have l := x.fst.fst.fst.snd
  have p := l.pair (r.fst.congr (fun i => (y i).metadata))
  have z := paid_post (fun i => (s i).report _ _ _ (y i)) (fun i => (X₀ i).1.1.1.root)
  exact p.thenPaid (z.mono (fun _ => rate_le_tariff ..))

end NR53.Repair.Actual.Observed
