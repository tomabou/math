import NR15.Flag.StrokeChosen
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


def Decided (z : Branched.Job F) (m : ℕ) : Prop :=
  clip (Forest.count z.1.2.2.1+1) (chosen z m) (Branched.measure z m) =
     Branched.measure z (chosen z m)

theorem paid_pair (v : ∀ i, Decided (Z i) (M i)) :
    Paid F (fun i => (Decision.parts (Z i),M i,measure (Z i) (M i)))
      (fun i => (chosen (Z i) (M i),measure (Z i) (chosen (Z i) (M i))))
      (fun i => work (Z i)) := by
  let X := fun i => (Decision.parts (Z i),M i,measure (Z i) (M i))
  let T := fun i => work (Z i)
  have q := readyWork Z
  have k := Paid.input (F:=F) (a:=X) (T:=T)
  have y := (k.fst.pair k.snd.fst).seq (paid_capPlan (fun i => Decision.parts (Z i)) M)
  have b i : ((planTo (Z i).1 (M i)).2.1.1:ℝ) ≤ T i :=
    q.line i (plan_small _ _).le
  have d := ((y.pair k.snd.snd).seq
    (paid_extreme q.budget b))
  have j := (y.snd.fst.fst.pair (d.pair k.snd.snd)).seq (paid_clip q.budget b)
  exact d.pair (j.congr (fun i => v i))


def invoice (δ : ℝ) (z : Branched.Job F) (b m : ℕ) :=
  Window.fee δ z (Window.height z b) (Window.columns z b) b m

def source (z : Branched.Job F) (v : RankedGrid F) (b m : ℕ) := (Decision.parts z,v,b,m)

def plan (z : Branched.Job F) (m : ℕ) := lift z (chosen z m)

def proposal (z : Branched.Job F) (m : ℕ) :=
  (plan z m,Branched.measure z m,Branched.measure z (chosen z m))

variable (e : ∀ i, Window.Cued (Z i) (V i) (Window.height (Z i) (B i)) (Window.columns (Z i) (B i)) (B i))
include e

theorem paid_proposal (d : 0 < δ) (v : ∀ i, Decided (Z i) (M i)) :
    Paid F (fun i => source (Z i) (V i) (B i) (M i)) (fun i => proposal (Z i) (M i))
      (fun i => invoice δ (Z i) (B i) (M i)) := by
  let T i := invoice δ (Z i) (B i) (M i)
  have l i : work (Z i) ≤ T i := Window.work_le ..
  have h := (readyWork Z).budget.grow l
  have u := Paid.input (a:=fun i => source (Z i) (V i) (B i) (M i)) (F:=F) (T:=T)
  have a := (u.fst.pair (u.snd.fst.pair u.snd.snd.fst)).seq (Window.fixed_sizes Z V B h)
  have w := (a.pair u.snd.snd.snd).seq (Window.query Z V (fun i => Window.height (Z i) (B i))
    (fun i => Window.columns (Z i) (B i)) B M)
  have g := w.seq (Window.paid_measure_layer e d)
  have k := (u.fst.pair (u.snd.snd.snd.pair g)).seq ((paid_pair v).mono l)
  have p := (u.fst.pair k).seq ((Decision.paid_lift Z _).mono l)
  exact p.pair (g.pair k.snd)

end NR15.Flag.Stroke
