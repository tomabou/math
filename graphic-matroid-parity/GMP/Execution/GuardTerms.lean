import GMP.Execution.GuardLoops
import Mathlib.Algebra.GroupWithZero.Basic

/-!
# Guarding scalar expressions with the original instruction set

The translation tests each divisor and each array index explicitly.
It inserts no new primitives. A zero divisor selects a scalar expression
that computes the specified answer without performing the division.
An out-of-range index selects the default without loading a cell.
-/

namespace GMP.Execution.ScalarTerm

open Domain ScalarTrace

variable {F X Y : Type}

def guardIndex {Y : Type} (op : Index Y) (a b : ReadView F X ℕ) : ScalarTerm F X Y :=
  match op with
  | .div => .branch (.idx .eq b (.lit .index 0))
      (.value .index (.lit .index 0)) (.idx .div a b)
  | .mod => .branch (.idx .eq b (.lit .index 0))
      (.value .index a) (.idx .mod a b)
  | .lt => .idx .lt a b
  | .le => .idx .le a b
  | .eq => .idx .eq a b
  | .add => .idx .add a b
  | .sub => .idx .sub a b
  | .mul => .idx .mul a b

def guardField (op : Arithmetic) (a b : ReadView F X F) : ScalarTerm F X F :=
  match op with
  | .div => .branch (.zero b) (.field .sub b b) (.field .div a b)
  | _ => .field op a b

def guardRead (d : Format F false Y) (a : ReadView F X (Array Y))
    (i : ReadView F X ℕ) (v : ReadView F X Y) : ScalarTerm F X Y :=
  .bind (.size a) <|
    .branch (.idx .lt (.comp (.fst .arg) i) (.snd .arg))
      (.input (.fst .arg) (.read d a i v))
      (.input (.fst .arg) (.value d v))

def protect {X Y : Type} : ScalarTerm F X Y → ScalarTerm F X Y
  | .idx op a b => guardIndex op a b
  | .field op a b => guardField op a b
  | .read d a i v => guardRead d a i v
  | .branch t p q => .branch t.protect p.protect q.protect
  | .bind p q => .bind p.protect q.protect
  | .input v t => .input v t.protect
  | t => t

variable [Field F] [DecidableEq F]

theorem guardIndex_spec (f : Index Y) (a b : ReadView F X ℕ) (x : X) :
    (guardIndex f a b).Defined x ∧
      Within ((idx f a b).eval x) ((guardIndex f a b).eval x) := by
  cases f <;> by_cases h : b.run x = 0 <;>
    simp [guardIndex,Defined,Index.allowed,eval,ReadView.run,Index.run,op,
      Within,choose,pureVal,h]

theorem guardField_spec (f : Arithmetic) (a b : ReadView F X F) (x : X) :
    (guardField f a b).Defined x ∧
      Within ((field f a b).eval x) ((guardField f a b).eval x) := by
  cases f <;> by_cases h : b.run x = 0 <;>
    simp [guardField,Defined,Arithmetic.allowed,eval,Arithmetic.run,op,Within,choose,h]

theorem guardRead_spec (d : Format F false Y) (a : ReadView F X (Array Y))
    (i : ReadView F X ℕ) (v : ReadView F X Y) (x : X) :
    (guardRead d a i v).Defined x ∧
      Within ((read d a i v).eval x) ((guardRead d a i v).eval x) := by
  have ha := d.positive
  by_cases h : i.run x < (a.run x).size
  · simp [guardRead,Defined,eval,Index.allowed,Index.run,ReadView.run,op,
      choose,join,Within,Format.access_eq,h]
    omega
  simp [guardRead,Defined,eval,Index.allowed,Index.run,ReadView.run,op,pureVal,
    choose,join,Within,Format.access_eq,h]
  omega

theorem protect_spec (t : ScalarTerm F X Y) (x : X) :
    t.protect.Defined x ∧ (t.protect.eval x).1 = (t.eval x).1 ∧
      (t.protect.eval x).2.length ≤ 5 * (t.eval x).2.length := by
  change t.protect.Defined x ∧ Within (t.eval x) (t.protect.eval x)
  induction t with
  | value | zero | neg | conj | disj | sparse | size => exact ⟨trivial,Within.refl _⟩
  | idx f a b => exact guardIndex_spec f a b x
  | field f a b => exact guardField_spec f a b x
  | read d a i v => exact guardRead_spec d a i v x
  | input v _ ih => exact ih (v.run x)
  | branch b p q test yes no =>
    refine ⟨⟨(test x).1,?_⟩,Within.choose (test x).2 (yes x).2 (no x).2⟩
    split
    · exact (yes x).1
    exact (no x).1
  | bind p q ih ik =>
    exact ⟨⟨(ih x).1,(ik _).1⟩,Within.join (ih x).2 (fun _ => (ik _).2)⟩

end GMP.Execution.ScalarTerm

