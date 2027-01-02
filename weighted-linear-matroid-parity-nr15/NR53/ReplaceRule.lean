import NR53.ReplaceFork
import NR53.FixedLogic

/-! Executed normalization. Ratios use a half-open price window, the zero-denominator branch is unreachable under the pivot invariant. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Replace
open Matrix Finset Elim
variable {F : Type} [Field F] {X : Type} {I : Type*} {n t i b d : ℕ}

variable [DecidableEq F]

abbrev Directive := ℕ × Mem ℤ × ℤ × ℤ × Mem Bool
abbrev Settings := ℕ × Mem Directive

def eligible (q : Directive) (z : Mem F) (j : ℕ) :=
  decide (q.2.1 j = q.2.2.1) && !decide (z j = 0)

def key (q : Directive) (j : ℕ) : ℤ := if q.2.2.2.2 j then 1 else 0
def pivot (t : ℕ) (q : Directive) (z : Mem F) := largest (eligible q z) (key q) t

def window (q : Directive) (a i : ℕ) :=
  let x := q.2.1 i - q.2.1 a
  decide (0 ≤ x) && !decide ((2:ℕ) * q.2.2.2.1 ≤ x)

def ratio (q : Directive) (z : Mem F) (a i : ℕ) :=
  if window q a i then z i / z a else 0

def unit (F : Type) [Field F] (a i : ℕ) : F := if i = a then 1 else 0

def oldRule (q : Settings) (i : ℕ) (z : Mem F) : Change F :=
  let a := (q.2 i).1
  (a,tab 0 q.1 fun j => z j - unit F a j)

def newRule (q : Settings) (i : ℕ) (z : Mem F) : Change F :=
  let a := pivot q.1 (q.2 i) z
  (a,tab 0 q.1 fun j => unit F a j - ratio (q.2 i) z a j)

def rule (old : Bool) (q : Settings) : Rule F :=
  if old then oldRule q else newRule q

theorem pad_rule (old : Bool) (q : Settings) (i : ℕ) (z : Mem F) :
    Pad q.1 (rule old q i z).2 := by
  intro j h
  cases old <;> simp [rule,oldRule,newRule,h]

def menu (F : Type) [Field F] [DecidableEq F] (old : Bool) (q : I → Settings) :
    Table F Settings I := ⟨q,fun i => (q i).1,fun i => rule old (q i),old⟩

theorem paid_rule (q : I → Settings) (h : ∀ i, 0 < (q i).1) (old : Bool) :
    (menu F old q).Calls := by
  let D := Settings × ℕ × Mem F
  let a := fun i : I × ℕ × Mem F => (q i.1,i.2)
  let T := fun i : I × ℕ × Mem F => ((q i.1).1:ℝ)
  have B : Budget T := Budget.of_nat (fun i => h i.1)
  have x := Fixed.var (F:=F) (X:=D)
  have y := Fixed.var (F:=F) (X:=D × ℕ)
  have m := y.fst.fst.snd.get y.fst.snd.fst
  cases old
  · have g := ((m.snd.fst.get y.snd).sameInt m.snd.snd.fst).both (y.fst.snd.snd.get y.snd).isZero.neg
    have k := (m.snd.snd.snd.snd.get y.snd).branch (Fixed.int 1) (Fixed.int 0)
    have w := x.fst.fst.argmax g k a B (fun _ => le_rfl)
    have l := Fixed.var (F:=F) (X:=(D × ℕ) × ℕ)
    have u := l.fst.fst.fst.snd.get l.fst.fst.snd.fst
    have z := l.fst.fst.snd.snd
    have v := (u.snd.fst.get l.snd).minus (u.snd.fst.get l.fst.snd)
    have c := ((Fixed.int 0).le v).both (((Fixed.num 2).scale u.snd.snd.snd.fst).le v).neg
    have r := c.branch ((z.get l.snd).div (z.get l.fst.snd)) (Fixed.lit 0)
    have e := Fixed.by_test (l.snd.eq l.fst.snd) (Fixed.lit 1) (Fixed.lit 0)
    exact w.pair (((Paid.input (a:=a)).pair w).seq
      ((Fixed.left.seq x.fst.fst).payTab (.lit 0) (e.sub r) _ B (fun _ => le_rfl)))
  · have w := (x.fst.snd.get x.snd.fst).fst
    have e := Fixed.by_test (y.snd.eq m.fst) (Fixed.lit 1) (Fixed.lit 0)
    exact (w.paid a B).pair (x.fst.fst.payTab (.lit 0)
      ((y.fst.snd.snd.get y.snd).sub e) a B (fun _ => le_rfl))

end NR53.Replace
