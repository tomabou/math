import NR15.Run.Bill

/-! A divide-and-conquer call. Compute the left subproblem,
use its answer to prepare the right subproblem, and return the
second answer. Costs include both guards and the control stack. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.CDQ
open NR53 NR15.Run
variable {F X : Type} [Field F] [DecidableEq F]
    {base : Row X X} {cross : Row (X × X) X} {take : X → X}
    {l r : Code F X X} {m : Code F (X × X) X}


inductive Route (take : X → X) (base : Row X X) (cross : Row (X × X) X) :
    ℕ → X → X → ℝ → Prop where
  | leaf {x y t} : 1 ≤ t → base x y t → Route take base cross 0 x y t
  | node {n x w v y t u b} : 1 ≤ b →
      Route take base cross n (take x) w t → cross (x,w) v b →
      Route take base cross n v y u → Route take base cross (n+1) x y (t+b+u)

def once : Code F (((X × ℕ) × ℕ) × X) Bool :=
  .seq (.pair (.seq .fst .snd) (.num 0)) .eq
def code (l r : Code F X X) (m : Code F (X × X) X) : Code F (X × ℕ) X :=
  .divide l (.pair (.num 2) .fst) (.branch once (.seq .snd r) .snd)
    (.branch (.seq .fst once) (.seq (.pair (.seq .fst .snd) .snd) m) .snd) .snd

theorem zero (x : X) : (code l r m).run (x,0) =
    ((l.run x).1,(l.run x).2+1) := by rfl

theorem step (x : X) (n : ℕ) :
    (code l r m).run (x,n+1) =
    let a := r.run x
    let b := (code l r m).run (a.1,n)
    let c := m.run (x,b.1)
    let d := (code l r m).run (c.1,n)
    (d.1,a.2+b.2+c.2+d.2+20) := by
  simp only [code,once,Code.run]
  rw [descend]
  simp only [iterations,decide_true,Nat.one_ne_zero,decide_false,Bool.false_eq_true,ite_true,ite_false]
  congr 1
  omega

end NR15.Flag.CDQ
