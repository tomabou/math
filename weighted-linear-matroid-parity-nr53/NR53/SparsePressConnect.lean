import NR53.SparsePressReady
import NR53.PageSparseBill
import NR53.RapidNormalize
import NR53.PinQueueRunCost
import NR53.LightPeelScan

/-! Carry out a certified exchange using the depot and the normalized flags alone. No dense archive of old columns is required by this program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}
variable {m₀ : Bool} {t : Replace.Packet F}
open Postorder
variable {D Y : Postorder.Job F} {g₀ : Fin n ≃ Fin D.width} {u₀ : Fin n ≃ Fin Y.width}
  {Z W : List (Fin n)} {cut len : ℕ → ℕ} {lag : Grid ℤ}
open Postorder.Split
variable {ι : Type*} {δ : ℝ} {Y₀ : Sheet F}
open Pages.Compressed Phys.Reader.Collect.Balance

def priceWithPiles (δ : ℝ) (y : Sheet F) (u : ℝ) (b : ℕ) :=
  let d := y.1.1.1.1.1.2
  u + (revisionTime (9/4+δ) d (normInput y).1 +
    sparsePrice δ (compileJob (normInput y)).width b d (2*d) (ceiling y))

set_option maxHeartbeats 1400000 in
theorem paid_exchange (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (U : ι → ℝ) (C : ι → ℕ) (p₀ : Budget U)
    (c₀ : ∀ i, (compileJob (normInput (a i))).count ≤ C i)
    (y₀ : Paid F a (fun i => sparseInput (a i)) U) :
    Paid F a (fun i => (press (a i),clips (a i))) (fun i => priceWithPiles δ (a i) (U i) (C i)) := by
  let B := fun i => priceWithPiles δ (a i) (U i) (C i)
  let D := fun i => (a i).1.1.1.1.1.2
  let J := fun i => normInput (a i)
  let M := fun i => compileJob (J i)
  let V := fun i => revisionTime (9/4+δ) (D i) (J i).1
  let W := fun i => sparsePrice δ (M i).width (C i) (D i) (2*D i) (ceiling (a i))
  have hs : (2:ℝ) < 9/4+δ := by linarith
  have w (i) : Sized (J i).1 (D i) := (g i).1.1
  have r (i) : 0 ≤ V i := zero_le_one.trans (fieldsFit hs.le (w i)).1
  have s (i) : 0 ≤ W i := zero_le_one.trans (price_min ..)
  have u := p₀.nonneg
  have p (i) : U i ≤ B i := le_add_of_nonneg_right (add_nonneg (r i) (s i))
  have q (i) : V i ≤ B i := le_add_of_nonneg_of_le (u i) (le_add_of_nonneg_right (s i))
  have t (i) : W i ≤ B i := le_add_of_nonneg_of_le (u i) (le_add_of_nonneg_left (r i))
  have e := Paid.input (F:=F) (a:=a) (T:=B)
  have b := y₀.mono p
  have l := b.fst.seq ((paid_revision _ D hs (square_product F δ h) w).mono q)
  have y := b.seq ((pay_compile (fun i => sparseInput (a i)) (d₀:=D) hs.le w).mono q)
  let O : ι → Pages.Operand F := fun i => ((a i).2.2.1.2.1,M i)
  choose Z hz using fun i => (g i).1.2
  have v := paid_from_piles h O Z (fun i => (hz i).1)
    (fun i => (a i).1.2) (fun i => ceiling (a i)) (fun i => (g i).2.1) (fun i => (g i).2.2)
  have p (i) : archiveBill δ (O i) (Z i).length (ceiling (a i)) ≤ W i :=
    price_mono h le_rfl (c₀ i) (hz i).2.1.le (hz i).2.2 le_rfl
  have out := l.pair (((e.snd.snd.fst.snd.fst.pair y).pair e.fst.snd).seq
    (v.mono (fun i => (p i).trans (t i))))
  have f := Fixed.var (F:=F) (X:=Tableau F × Replace.Packet F × Split.Table)
  exact out.thenFixed ((f.fst.pair f.snd.fst).pair f.snd.snd)
    (fun i => (fieldsFit hs.le (w i)).1.trans (q i))

/-! Opening fee for the projected packed reader. No record-count times full-width product occurs in this fee. -/
section
open Phys.Reader.Collect.Splitter

def compacted (z : Depot F) := compact z.1.1.1.1.1 (Reduce.pack z.1.1.1.1.1 (initialArchive z))

theorem read_pos (z : Depot F) : 1 ≤ readerFee (unroll z) := by
  unfold readerFee
  exact_mod_cast Nat.mul_pos (by omega : 0 < (unroll z).1.1.1+12*eventCount (unroll z)+4)
    (rate_pos (firstView (unroll z)))

theorem compacted_paid (a : ι → Depot F) (g : ∀ i, runsReady (a i)) :
    Paid F a (fun i => compacted (a i)) (fun i => readerFee (unroll (a i))) := by
  have q := fixed_unroll.paid a (fun i => read_pos (a i))
  have e (i : ι) : Phys.Reader.Collect.Rapid.Good (unroll (a i)).1.1.1 (unroll (a i)) := by
    rw [(g i).size];exact g i
  apply (q.seq (Phys.Reader.Collect.Splitter.opening _ e)).congr
  intro i
  rw [(g i).size];rfl

def openTime (y : Sheet F) :=
  readerFee (unroll y.1) + tickets y.1 + Reduce.Peel.area y.2.2.1

theorem open_bounds (y : Sheet F) :
    1 ≤ openTime y ∧ readerFee (unroll y.1) ≤ openTime y ∧
    (tickets y.1 : ℝ) ≤ openTime y ∧ Reduce.Peel.area y.2.2.1 ≤ openTime y := by
  have p := read_pos y.1
  have t := (Reduce.Peel.area_ok y.2.2.1).1
  have c := Nat.cast_nonneg (α:=ℝ) (tickets y.1)
  unfold openTime; constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

end

/-! The entry point for a sparse exchange. Every input handle now comes from the raw restart sheet. -/
theorem paid_input (a : ι → Sheet F) (g : ∀ i, runsReady (a i).1) :
    Paid F a (fun i => sparseInput (a i)) (fun i => openTime (a i)) := by
  let U := fun i => openTime (a i)
  let N := fun i => (a i).1.1.1.1.1.1
  let Q := fun i => Reduce.pack (N i) (initialArchive (a i).1)
  let P := fun i => (a i).2.2.2
  have b := fun i => open_bounds (a i)
  have y := Paid.input (F:=F) (a:=a) (T:=U)
  have r := y.fst.seq ((compacted_paid (fun i => (a i).1) g).mono (fun i => (b i).2.1))
  have d := y.fst.fst.fst.fst.fst.fst
  have s := Reduce.Peel.paid_projection N Q P (T:=U) (fun i => (b i).1)
    (fun i => (Nat.cast_le.mpr (ticket_pack _)).trans (b i).2.2.1)
  have k := (d.pair (r.pair y.snd.snd.snd)).seq s
  have l := (y.snd.snd.fst.pair k.snd.fst).seq
    ((Reduce.Peel.paid_output _).mono (fun i => (b i).2.2.2))
  exact (y.snd.fst.pair (l.pair k.snd.snd)).pair k.fst

def pressTime (δ : ℝ) (y : Sheet F) := priceWithPiles δ y (openTime y) (tickets y.1)

theorem paid_sparse (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) :
    Paid F a (fun i => (press (a i),clips (a i))) (fun i => pressTime δ (a i)) :=
  paid_exchange h a g _ _ (fun i => (open_bounds (a i)).1)
    (fun i => direct_size (a i).1 (a i).2.2) (paid_input a l)

end NR53.Branched.Restart
