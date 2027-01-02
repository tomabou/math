import NR53.HeavyPlan
import NR53.ReplaceRule

/-! Pay for a single scan of scores on precisely the eligible indices. The selected index also determines the denominator of every recorded coefficient. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Replace
open Matrix Finset Elim
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {n t i j : ℕ}

def grade (n : ℕ) (c : Directive) (r : Mem ℤ) (i : ℕ) :=
  Heavy.score n (r i) (c.2.2.2.2 i)

def vote (n : ℕ) (c : Directive) (r : Mem ℤ) (z : Mem F) :=
  largest (eligible c z) (grade n c r) n

def ballot (q : Settings) (r : Grid ℤ) (i : ℕ) (z : Mem F) : Change F :=
  let a := vote q.1 (q.2 i) (r i) z
  (a,tab 0 q.1 fun j => unit F a j - ratio (q.2 i) z a j)

theorem pad_ballot (q : Settings) (r : Grid ℤ) (i : ℕ) (z : Mem F) :
    Pad q.1 (ballot q r i z).2 := by
  intro j h
  simp [ballot,h]

abbrev Voter (F : Type) := (Settings × Grid ℤ) × ℕ × Mem F

theorem paid_ballot (a : I → Voter F) (h : ∀ i, 0 < (a i).1.1.1) :
    Paid F a (fun i => ballot (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2)
      (fun i => ((a i).1.1.1:ℝ)) := by
  let D := Voter F
  let T := fun i => ((a i).1.1.1:ℝ)
  have B : Budget T := Budget.of_nat h
  have x := Fixed.var (F:=F) (X:=D)
  have y := Fixed.var (F:=F) (X:=D × ℕ)
  have m := y.fst.fst.fst.snd.get y.fst.snd.fst
  have g := ((m.snd.fst.get y.snd).sameInt m.snd.snd.fst).both (y.fst.snd.snd.get y.snd).isZero.neg
  have k := Heavy.fixed_score y.fst.fst.fst.fst ((y.fst.fst.snd.get y.fst.snd.fst).get y.snd)
    (m.snd.snd.snd.snd.get y.snd)
  have w := x.fst.fst.fst.argmax g k a B (fun _ => le_rfl)
  have l := Fixed.var (F:=F) (X:=(D × ℕ) × ℕ)
  have u := l.fst.fst.fst.fst.snd.get l.fst.fst.snd.fst
  have z := l.fst.fst.snd.snd
  have v := (u.snd.fst.get l.snd).minus (u.snd.fst.get l.fst.snd)
  have c := ((Fixed.int 0).le v).both (((Fixed.num 2).scale u.snd.snd.snd.fst).le v).neg
  have r := c.branch ((z.get l.snd).div (z.get l.fst.snd)) (Fixed.lit 0)
  have e := Fixed.by_test (l.snd.eq l.fst.snd) (Fixed.lit 1) (Fixed.lit 0)
  exact w.pair (((Paid.input (a:=a)).pair w).seq
    ((Fixed.left.seq x.fst.fst.fst).payTab (.lit 0) (e.sub r) _ B (fun _ => le_rfl)))

end NR53.Replace
