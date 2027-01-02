import NR53.InitLabPeriodBillRows
import NR53.Amortized

/-! A whole pass across the current forest pays for the actual table sizes in that pass. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  open Matrix Bands
open scoped Classical
open Recovery Recovery.Labels Substitute Substitute.Pool

namespace WalkData
variable (f : I → WalkData F) (c : I → Recovery.Book F) (g : Budget T)
  (h : ∀ i, (f i).price ≤ T i) (r : ∀ i, (f i).Chargeable)
include g h r

private abbrev WriteArg (F : Type) := (WalkData F × Mem Ids) × Recovery.Book F

set_option maxHeartbeats 700000 in
theorem pay_write :
    Paid F (fun i => ((f i,(f i).bins),c i)) (fun i => (f i).write (c i)) T := by
  let D := fun i => (f i).size
  let U := fun i => (f i).priceAt
  let s := fun i => scan (c i) (fun j k => store k ((f i).address j) ((f i).page j))
  let input := fun i => ((f i,(f i).bins),c i)
  have first := Paid.input (F:=F) (a:=input) (T:=T)
  refine Paid.amortized (a:=input) (n:=D) (s:=s) (U:=U) g (fun i j _ => (f i).one_price j) 4
    ?_ first.fst.fst.fst.fst.fst.fst first.snd ?_
  · intro i
    push_cast
    exact (f i).sum_prices.trans (mul_le_mul_of_nonneg_left (h i) (by positivity))
  have l : Budget (fun i : Tick D => U i.1 i.2.val) := fun i => (f i.1).one_price i.2.val
  have v := Fixed.var (F:=F) (X:=(WriteArg F × ℕ) × Recovery.Book F)
  have j := v.fst.snd
  have y := v.fst.fst.fst
  have a := v.snd.pair (y.fst.snd.fst.inc j)
  let inp := fun i : Tick D => ((((f i.1,(f i.1).bins),c i.1),i.2.val),s i.1 i.2.val)
  have w := (y.pair j).paid inp l
  have q := w.seq (pay_page (fun i : Tick D => f i.1) (fun i => i.2.val) l
    (fun i => r _ _ i.2.isLt))
  have v₁ := Fixed.var (F:=F) (X:=(Recovery.Book F × ℕ) × Recovery.Page F)
  change Paid F inp (fun i => store (s i.1 i.2.val) ((f i.1).address i.2.val)
    ((f i.1).page i.2.val)) _
  exact ((a.paid inp l).pair q).thenFixed (v₁.fst.fst.put v₁.fst.snd v₁.snd) l

omit g h r in
theorem pay_step (x : I → WalkData F × Recovery.Book F)
    (b : Budget T) (t : ∀ i, (x i).1.price ≤ T i) (p : ∀ i, (x i).1.Chargeable) :
    Paid F x (fun i => step (x i)) T := by
  let y := fun i => (x i).1
  have v := Fixed.var (X:=WalkData F × Recovery.Book F) (F:=F)
  have u := v.paid x b
  have e : ∀ i, ((y i).size:ℝ) ≤ T i := by
    intro i
    apply le_trans _ (t i)
    change ((y i).size:ℝ) ≤ (y i).price
    unfold price
    nlinarith [Nat.cast_nonneg (α:=ℝ) (y i).pool.card, Nat.cast_nonneg (α:=ℝ) (y i).size]
  exact (u.fst.seq (pay_advance y b e)).pair
    (((u.fst.pair (u.fst.seq (pay_bins y b e))).pair u.snd).seq
      (pay_write y _ b t p))
end WalkData

end NR53.Branched.Rescan.Period
