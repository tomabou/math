import NR53.InitLabPeriodBroadSpace
import NR53.SparsePressFlight
import NR53.SparsePressInvoice
import NR53.SparsePressResumed

/-! A stationary restart costs one page. The directory returned alongside it has its own reader bounds. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Wedge Spin Spin.Fold Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m d o k i j p r : ℕ} {x : Refill.File F} {y : Cabinet F}
namespace Bound
namespace Broad
open Restart Ordinary Phase Substitute.Pool
variable {a : Settings} {A : Mat F a.1.1 a.1.2}
  {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d} {z : State F} {N : ℕ}
variable {δ : ℝ} {I : Type*} {T : I → ℝ} {Q : I → ℕ}
open Packing

def fee (δ : ℝ) (u N : ℕ) : ℝ := (u^15:ℕ)*NR53.Interval.rate δ u N

structure Backing (δ : ℝ) (a : Settings) (z : State F) (N : ℕ) : Prop where
  ready : Restart.Supported (plain a z)
  time : afterTime δ (plain a z) ≤ 41020 * fee δ a.2.1.1 N
  depth : readFactor (plain a z) ≤ logFactor N
  book : Slim.bookCost (slots a z).1 ≤ 499 * fee δ a.2.1.1 N
  tariff : Slim.tariff (slots a z).1 ≤ 17 * logFactor N

theorem backing (h : 0 < δ) (q : Current a A w L z) (r : Room a z N)
    (u : Rescan.Light z N) (t : logFactor (Roll.depth (unroll z.2.1.1)) ≤ 8*logFactor N) :
    Backing δ a z N := by
  have b := archive r u t
  have l := r.main
  have v : 0 < a.2.1.1 := by
    have w := r.row
    exact Nat.pos_of_ne_zero (by intro y;rw [y,zero_pow (by decide)] at w; omega)
  have f : Rounds.trimmedPage δ (a.2.1.1^12) N ≤ fee δ a.2.1.1 N :=
    (Rounds.trimmed_plain _ _ _).trans_eq (page_eq v)
  have a₀ := invoice h q.full q.ordered masked (Tight.refl q.valid.basis) q.sums
  refine ⟨Restart.supported q.full q.ordered masked (Tight.refl q.valid.basis) q.sums,
    ?_,a₀.read.trans b.books_log,?_,?_⟩
  · exact a₀.time.trans ((b.hand h (by omega)).trans (mul_le_mul_of_nonneg_left f (by norm_num)))
  · exact a₀.build.trans ((b.book_bound h).trans (mul_le_mul_of_nonneg_left f (by norm_num)))
  exact a₀.tariff.trans ((Nat.add_le_add b.books_log b.logs).trans (by omega))

/-! Empty physical revision on the supplied surface. An index stack from an earlier epoch is never read. -/
abbrev Input (F : Type) := Settings × Answer × Branched.Surface F

def before (a : Settings) (z : State F) : Input F := (a,z.1,z.2.1)
def result (a : Settings) (z : State F) := (before a (clean a z),slots a z)

theorem fixed_plain : Fixed F (fun y : Input F =>
    sheet y.1.1.1 y.1.1.2 y.2.2.1 y.2.2.2.2 y.2.1 y.2.1 y.2.2.2.1) := by
  have t := Fixed.var (F:=F) (X:=Input F)
  have b := t.snd.snd
  have sizes := t.fst.fst.snd.pair (t.fst.fst.fst.pair b.fst.fst.fst.fst.fst.fst)
  exact b.fst.pair ((sizes.pair (b.snd.snd.pair (t.snd.fst.pair t.snd.fst))).pair b.snd.fst)

set_option maxHeartbeats 1000000 in
theorem program (h : 0 < δ) (a : I → Settings) (z : I → State F) (N : I → ℕ)
    (g : ∀ i, Backing δ (a i) (z i) (N i)) :
    Paced F (fun i => before (a i) (z i)) (fun i => result (a i) (z i))
      (fun i => fee δ (a i).2.1.1 (N i)) (fun i => logFactor (N i)) := by
  let y := fun i => plain (a i) (z i)
  let W := fun i => afterTime δ (y i)
  let Q := fun i => readFactor (y i)
  let x := fun i => before (a i) (z i)
  have b : Budget W := fun i => (g i).ready.one h
  have t := Paced.input (F:=F) (a:=x) (T:=W) (Q:=Q)
  have v : Paced F x y W Q := t.thenFixed fixed_plain b
  have o := v.seq (paid_snapshot h y (fun i => (g i).ready.ready)
    (fun i => (g i).ready.runs) (fun i => (g i).ready.valid))
  have d : Paced F x (fun i => result (a i) (z i)) W Q :=
    (t.fst.pair (t.snd.fst.pair o.fst)).pair o.snd
  apply (d.cap (fun i => (g i).depth)).grow 41020
  intro i
  rw [Nat.cast_ofNat]
  exact (g i).time

end Broad
end Bound

end NR53.Branched.Rescan.Period
