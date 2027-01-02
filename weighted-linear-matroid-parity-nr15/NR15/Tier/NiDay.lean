import NR15.Tier.NhDay
import NR15.Tier.NgDay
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


def launched (solver : Tools F δ) (t : Stage F) (h : Pitch) (n i T : ℕ) [NeZero n]
    (clocks : Mem ℕ) (b : Port.Book F) (j₁ y₀ : Mem Bool) (y : Bunch F) :=
  let out := Restore.apply solver.ex solver.solver h n t.pairs i T b.1.1 j₁ (choice y y₀ b)
  (openedClocks t h i T clocks b j₁, out.1, afterOpen b out)

theorem pay_clocks
    (b : Budget S') (q : Paid F inp (fun i => (pts i).key) S')
    (len : ∀ i, ((pts i).d:ℝ) ≤ S' i)
    (size : ∀ i, ((ts i).pairs:ℝ) ≤ S' i)
    (p : Paid F inp (fun i => (ts i).pairs) S')
    (c : Paid F inp cs S') (u : Paid F inp is₀ S') (v : ∀ i, (is₀ i:ℝ) ≤ S' i)
    (t : Paid F inp Ts S') (j : Paid F inp js S') (bk : Paid F inp bs S') :
    Paid F inp (fun i => openedClocks (ts i) (pts i) (is₀ i) (Ts i) (cs i) (bs i) (js i)) S' := by
  have r : Paid F inp (fun i => (pts i).P) S' := q.snd.snd.snd.fst
  have f : Paid F inp (fun i => (pts i).d) S' := q.snd.snd.snd.snd.snd.fst
  have a := paid_ticks b size p r u v t j bk
  have z := Fixed.var (F:=F) (X:=ℕ × ℕ × ℕ × Mem ℕ)
  have h : Fixed F (fun x : (ℕ × ℕ × ℕ × Mem ℕ) × ℕ =>
      if x.2 < x.1.2.1 then 0 else x.1.2.2.2 x.2 + x.1.2.2.1) := by circuit
  exact (f.pair (u.pair (a.pair c))).seq (z.fst.payTab (.num 0) h _ b len)

set_option maxHeartbeats 1800000 in
theorem paced_open [∀ i, NeZero (ns i)]
    (hot : ∀ i, Restore.Admitted solver.ex solver.solver δ (pts i) (ns i) (ts i).pairs (is₀ i)
      (Ts i) (Bs i) (ks i) (Ls i) (bs i).1.1 (js i) (choice (ys i) (ys₀ i) (bs i)))
    (level : ∀ i, is₀ i < (pts i).d)
    (far : ∀ i, (pts i).far (is₀ i) ≤ (pts i).H) :
    Paced F (fun i => openJob (ts i) (pts i) (ns i) (is₀ i) (Ts i) (cs i) (bs i) (js i) (ys₀ i) (ys i))
      (fun i => launched solver (ts i) (pts i) (ns i) (is₀ i) (Ts i) (cs i) (bs i) (js i) (ys₀ i) (ys i))
      (fun i => openingPrice δ (ts i) (pts i) (is₀ i) (Ts i) (Bs i) (ks i) (Ls i) (bs i) (js i))
      (fun i => logFactor (36*(pts i).N)) := by
  let T := fun i => openingPrice δ (ts i) (pts i) (is₀ i) (Ts i) (Bs i) (ks i) (Ls i) (bs i) (js i)
  let Q := fun i => logFactor (36*(pts i).N)
  let X := fun i => openJob (ts i) (pts i) (ns i) (is₀ i) (Ts i) (cs i) (bs i) (js i) (ys₀ i) (ys i)
  obtain ⟨b,p₀,d₀,v⟩ := posted (solver:=solver) hot level far
  have a := Paid.input (F:=F) (a:=X) (T:=T)
  have q : Paid F X (fun i => (pts i).key) T := a.fst.fst
  have p : Paid F X (fun i => (ts i).pairs) T := a.fst.snd.snd.fst
  have u : Paid F X is₀ T := a.fst.snd.snd.snd.fst
  have t : Paid F X Ts T := a.fst.snd.snd.snd.snd.fst
  have j : Paid F X js T := a.fst.snd.snd.snd.snd.snd.snd.fst
  have c := pay_clocks b q d₀ p₀ p a.snd.fst u v t j a.snd.snd
  have z := (a.fst.paced Q).seq (Restore.pay_if (xs:=fun i => choice (ys i) (ys₀ i) (bs i))
    (os:=fun i => (bs i).1.1) (ps:=fun i => (ts i).pairs) solver.pos solver.hot hot)
  have h := a.snd.snd.paced Q
  exact (c.paced Q).pair (z.fst.pair
    ((z.snd.fst.pair h.fst.snd).pair (h.snd.fst.pair z.snd.snd)))

end NR15.Anchor
