import NR15.Tier.NbDay
import NR15.Tier.NdDay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Anchor


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Ride
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type} {δ : ℝ}
  {t : Stage F} {n d q k j i p r f u : ℕ}
  {V W : t.Snapshot} {X Y Z K J H : Selection t.pairs} {S S₀ : Selection t.rows}
  {b z : Port.Book F} {h : Pitch} {clocks : Mem ℕ} {y : Bunch F} {m : Chart.Marks F}
  {ν : ℤ}
local notation "A" => t.array.matrix
local notation "R" => radius t
local notation "cost₀" => markedCost t.charge V.marks


open NR15.Flag.Macro.Migrate
open NR53.Wedge.Spin.Deferred.Ledger NR53.Branched.Rescan.Period NR15.Root.Mid NR15.Root
variable {I : Type} [Fintype I] [DecidableEq I] [NeZero n]
  {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))} {D : I → Act F n}
  {book : Binder F} {side : EntryData F} {E : Mem ℕ} {deck : Deck F}
  {g : Part F n} {w : Fin t.pairs → ℤ}


open NR15.Flag.Lookahead NR15.Root.Solo NR15.Root.Solo.Relaunch NR15.Tune
open NR15.Tenure NR15.Marks NR15.Terrain
variable {a : Design} {ℓ w₀ j₀ T₀ k₀ L₁ B₀ : ℕ} {gate : Set (Fin n) → Prop}
    {clocks₁ : Mem ℕ} {x₀ y₀ j₁ : Mem Bool} {out : Direct.Storage F}

open NR15.Run
variable {pts : ι → Pitch} {ts : ι → Stage F} {ns is₀ Ts Bs ks Ls : ι → ℕ}
  {js ys₀ : ι → Mem Bool} {cs : ι → Mem ℕ} {bs : ι → Port.Book F} {ys : ι → Bunch F}
  {B : Type} {inp : ι → B} {S' : ι → ℝ} {solver : Tools F δ}


def openJob (t : Stage F) (h : Pitch) (n i T : ℕ) (clocks : Mem ℕ)
    (b : Port.Book F) (j₁ y₀ : Mem Bool) (y : Bunch F) :=
  (Restore.request h n t.pairs i T b.1.1 j₁ (choice y y₀ b),clocks,b)

def openingPrice (δ : ℝ) (t : Stage F) (h : Pitch) (i T B k L : ℕ) (b : Port.Book F)
    (j₁ : Mem Bool) :=
  Restore.tariff δ h i B k L (T < eligible t.pairs b.1.1 j₁ b.2.2.1)

theorem posted [∀ i, NeZero (ns i)]
    (hot : ∀ i, Restore.Admitted solver.ex solver.solver δ (pts i) (ns i) (ts i).pairs (is₀ i)
      (Ts i) (Bs i) (ks i) (Ls i) (bs i).1.1 (js i) (choice (ys i) (ys₀ i) (bs i)))
    (level : ∀ i, is₀ i < (pts i).d)
    (far : ∀ i, (pts i).far (is₀ i) ≤ (pts i).H) :
    let T := fun i => openingPrice δ (ts i) (pts i) (is₀ i) (Ts i) (Bs i) (ks i) (Ls i) (bs i) (js i)
    Budget T ∧ (∀ i, ((ts i).pairs:ℝ) ≤ T i) ∧ (∀ i, ((pts i).d:ℝ) ≤ T i) ∧
      (∀ i, (is₀ i:ℝ) ≤ T i) := by
  intro T
  have small (i) : Relaunch.soap (pts i).N (pts i).H ≤ T i := by
    unfold T openingPrice Restore.tariff
    split
    next h => exact ((hot i).2 h).1.soap solver.pos
    exact soap_bound (hot i).1.1 solver.pos
  have width (i) := Relaunch.soap_small.trans (small i)
  have count (i) : ((pts i).d:ℝ) ≤ T i := by
    apply le_trans _ (width i)
    apply Nat.cast_le.mpr
    have r := (hot i).1.1
    have t := level i
    have u := far i
    have h := (Nat.le_mul_of_pos_right _ r.large).trans r.room
    unfold Pitch.far at u
    omega
  exact ⟨fun i => soap_one.trans (small i),
    fun i => (Nat.cast_le.mpr (hot i).1.2).trans (width i),count,
    fun i => (Nat.cast_le.mpr (level i).le).trans (count i)⟩

theorem paid_ticks
    (b : Budget S') (size : ∀ i, ((ts i).pairs:ℝ) ≤ S' i)
    (p : Paid F inp (fun i => (ts i).pairs) S')
    (P : Paid F inp (fun i => (pts i).P) S') (u : Paid F inp is₀ S') (v : ∀ i, (is₀ i:ℝ) ≤ S' i)
    (t : Paid F inp Ts S') (j : Paid F inp js S') (bk : Paid F inp bs S') :
    Paid F inp (fun i => Restore.effort (pts i) (ts i).pairs (is₀ i) (Ts i)
      (bs i).1.1 (js i) (bs i).2.2.1) S' := by
  have r := Fixed.var (F:=F) (X:=ℕ × ℕ)
  have w := Fixed.var (F:=F) (X:=((ℕ × ℕ) × ℕ) × ℕ)
  have pw : Paid F inp (fun i => (pts i).P ^ is₀ i) S' :=
    ((P.pair u).seq (r.snd.payScan (.num 1) (w.fst.fst.fst.times w.snd) _ b v)).congr
      (fun _ => Pitch.powered ..)
  have e := pay_eligible b p size bk.fst.fst j bk.snd.snd.fst
  exact (t.pair (e.pair pw)).thenFixed
    (show Fixed F (fun t : ℕ × ℕ × ℕ => if t.1 < t.2.1 then t.2.2 else 0) by circuit) b

end NR15.Anchor
