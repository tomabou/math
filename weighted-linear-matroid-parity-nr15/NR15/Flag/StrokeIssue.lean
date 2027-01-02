import NR15.Flag.StrokeProposal
import NR15.Flag.StrokeMeter

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Stroke
open NR53 NR53.Branched NR53.Branched.Events NR53.Forest
open NR53.Front NR53.Phys NR53.Phys.Uncut
open NR15.Flag.Decision (chosen lift)
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {δ : ℝ}
    {Z : I → Branched.Job F} {M D B : I → ℕ} {V : I → RankedGrid F}


def prepared (z : Branched.Job F) (m : ℕ) : Depot F :=
  increase z.2 z.1.1.1 z.1.2.2.2 (plan z m).2.1

def clock (z : Branched.Job F) (m : ℕ) :=
  Branched.start (prepared z m) (chosen z m)

def issue (z : Branched.Job F) (v : RankedGrid F) (b m : ℕ) :=
  arguments (clock z m) (Window.axes z.2) (Window.height z b) (Window.columns z b) b v

variable (e : ∀ i, Window.Cued (Z i) (V i) (Window.height (Z i) (B i)) (Window.columns (Z i) (B i)) (B i))
    (v : ∀ i, Decided (Z i) (M i)) (d : 0 < δ)
include e v d

theorem paid_issue :
    Paid F (fun i => source (Z i) (V i) (B i) (M i))
      (fun i => issue (Z i) (V i) (B i) (M i)) (fun i => invoice δ (Z i) (B i) (M i)) := by
  let T i := invoice δ (Z i) (B i) (M i)
  have l i : work (Z i) ≤ T i := Window.work_le ..
  have h := (readyWork Z).budget.grow l
  have u := Paid.input (a:=fun i => source (Z i) (V i) (B i) (M i)) (F:=F) (T:=T)
  have m := (paid_proposal e d v).fst
  have k := (u.fst.pair (u.snd.fst.pair u.snd.snd.fst)).seq (Window.fixed_sizes Z V B h)
  have y := u.fst.snd
  have p := y.fst.fst.pair
    (u.fst.fst.fst.fst.pair (u.fst.fst.snd.snd.snd.pair (y.fst.snd.pair m.snd.fst)))
  have r (i) : (Window.axes (Z i).2:ℝ)*(((Z i).1.1.1:ℝ)+1) ≤ T i := by
    refine le_trans ?_ (l i)
    have d : ((Window.axes (Z i).2:ℝ)+1)*(((Z i).1.1.1:ℝ)+1) ≤ work (Z i) :=
      (le_add_of_nonneg_left (zero_le_one.trans (aspect_bound _))).trans (box (plain (Z i))).1
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans d
  have q := p.seq (Forest.paid_raised h r)
  have j := Fixed.var (F:=F) (X:=PricedData F × ℕ)
  have w := j.fst.pair ((Fixed.int 0).pair
    (((Fixed.num 2).times j.snd).pair (Fixed.num 0).empty))
  have a := w.pair ((Fixed.num 0).pair (Fixed.lit 0).empty.empty)
  have c := ((q.pair m.fst).thenFixed a h).pair y.snd
  exact (k.snd.fst.pair (y.fst.fst.fst.fst.fst.pair u.snd.snd.fst)).pair (c.pair u.snd.fst)

end NR15.Flag.Stroke
