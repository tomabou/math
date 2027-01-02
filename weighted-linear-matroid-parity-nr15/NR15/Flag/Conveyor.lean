import NR15.Flag.Decision
import NR15.Digit.Bare

/-! Computing the displacement vector, its time bound, and the tree
on the reduced numerical interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Decision
open NR53 NR53.Branched NR53.Branched.Events NR53.Forest
open Phase Locations Graph
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {Z : I → Branched.Job F} {M D : I → ℕ}

def parts (z : Branched.Job F) := (z.1,Digit.skin z.2)

theorem paid_delta (v : ∀ i, Exact (Z i) (M i)) :
    Paid F (fun i => (parts (Z i),M i,measure (Z i) (M i)))
      (fun i => (delta (Z i) (M i),measure (Z i) (delta (Z i) (M i))))
      (fun i => work (Z i)) := by
  let X := fun i => (parts (Z i),M i,measure (Z i) (M i))
  let T := fun i => work (Z i)
  have q := readyWork Z
  have k := Paid.input (F:=F) (a:=X) (T:=T)
  have y := (k.fst.pair k.snd.fst).seq (paid_capPlan (fun i => parts (Z i)) M)
  have b i : ((planTo (Z i).1 (M i)).2.1.1:ℝ) ≤ T i :=
    q.line i (plan_small _ _).le
  have d := ((y.pair k.snd.snd).seq
    (paid_extreme q.budget b)).congr (fun i => (v i).width)
  have j := (y.snd.fst.fst.pair (d.pair k.snd.snd)).seq (paid_clip q.budget b)
  exact d.pair (j.congr (fun i => (v i).amounts))

theorem paid_lift (Z : I → Branched.Job F) (D : I → ℕ) :
    Paid F (fun i => (parts (Z i),D i,measure (Z i) (D i)))
      (fun i => lift (Z i) (D i)) (fun i => work (Z i)) := by
  let X := fun i => (parts (Z i),D i,measure (Z i) (D i))
  let T := fun i => work (Z i)
  have q := readyWork Z
  have w := Paid.input (F:=F) (a:=X) (T:=T)
  have p := (w.fst.pair w.snd.fst).seq (paid_capPlan (fun i => parts (Z i)) D)
  have s := w.snd.snd
  have t := w.fst.fst.snd.snd.fst
  have u := paid_shift (F:=F) (m:=fun i => (Z i).1.1.1) (t:=fun i => (Z i).1.2.2.1)
    (g:=fun i => (planTo (Z i).1 (D i)).2.1)
    (u:=fun i => measure (Z i) (D i)) q (fun i => by unfold spanTree;omega)
      (fun i => plan_small _ _) (fun i => by unfold spanTree;omega)
  have n := w.fst.fst.fst.fst
  have v := (n.pair (t.pair (p.snd.fst.pair s))).seq u
  have a : Paid F X (fun i => ((Z i).1.1.1,planAt (Z i) (D i))) T :=
    n.pair (p.fst.pair (p.snd.fst.pair (p.snd.snd.fst.pair (s.pair v))))
  have g := Fixed.var (F:=F) (X:=ℕ × Plan)
  have m := Fixed.var (F:=F) (X:=(ℕ × Plan) × ℕ)
  have z := m.fst.snd
  have k := z.fst.fst.dec (z.snd.snd.snd.fst.get (z.snd.fst.snd.fst.get m.snd))
  have j := g.fst.payTab (.num 0) k (fun i => ((Z i).1.1.1,planAt (Z i) (D i)))
    q.budget (fun i => q.line i (by unfold spanTree;omega))
  exact w.snd.fst.pair ((a.seq j).pair v.snd)

theorem paid_choose (v : ∀ i, Exact (Z i) (M i)) :
    Paid F (fun i => (parts (Z i),M i,measure (Z i) (M i)))
      (fun i => lift (Z i) (delta (Z i) (M i))) (fun i => work (Z i)) :=
  (Paid.input.fst.pair (paid_delta v)).seq (paid_lift Z _)

end NR15.Flag.Decision

