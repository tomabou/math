import FastLDMI.Audit.Matoya.Scalar
import LDMI.Storage
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Local rule with signed operands

The input and output types of Matoya's code denote the contents of the
slots. At a signed operation, its two input words are integers. The
equation involving casts ties those words to the denotation, and is a
judgement, never a test. No numerator, denominator, division, or
rounding operation occurs in this semantics.

The three alias rules use the same fields or bits. In particular the
mask alias does not call a finset enumeration. The additional slot
certificate for reads is given in `Access.lean`.
-/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

open Report

/-- The result word of the instruction is computed before interpretation. -/
def result (s : Signed) : Report K ℚ :=
  single (s.out : ℚ) (.signed s)

def words (a b : ℤ) : ℚ × ℚ := (a,b)

theorem words_injective : Function.Injective (fun p : ℤ × ℤ => words p.1 p.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [words,Prod.mk.injEq,Int.cast_inj] at h
  exact Prod.ext h.1 h.2

def arithmetic2 (s : ℤ → ℤ → Signed) (x : ℚ × ℚ) (r : Report K ℚ) :=
  ∃ a b : ℤ, x = words a b ∧ r = result (s a b)

def compare2 (x : ℚ × ℚ) (r : Report K Bool) :=
  ∃ a b : ℤ, x = words a b ∧ r = single (decide (a ≤ b)) (.le a b)

def retype (decode : B → A) (x : A) (r : Report K B) :=
  decode r.value = x ∧ r.steps = [.alias] ∧ r.peak = 3

def fire [Field K] (z : K → Bool) {o : Ops K ℚ} {f : A → B}
    (a : Atom o f) (x : A) (r : Report K B) : Prop :=
  match a with
  | .fzero => r = single 0 .fzero
  | .fone => r = single 1 .fone
  | .add => r = single (x.1 + x.2) (.add x.1 x.2)
  | .sub => r = single (x.1 - x.2) (.sub x.1 x.2)
  | .mul => r = single (x.1 * x.2) (.mul x.1 x.2)
  | .isZero => r = single (z x) (.isZero x)
  | .wzero => r = result .zero
  | .plus => arithmetic2 .plus x r
  | .minus => arithmetic2 .minus x r
  | .half => False
  | .le => compare2 x r
  | .lit b => r = single b (.bit b)
  | .izero => r = single 0 .izero
  | .next => r = single x.succ (.next x)
  | .prev => r = single x.pred (.prev x)
  | .ilt => r = single (decide (x.1 < x.2)) (.ilt x.1 x.2)
  | .ieq => r = single (decide (x.1 = x.2)) (.ieq x.1 x.2)
  | .imod2 => r = single (x % 2) (.imod2 x)
  | .first _ => r = single 0 .first
  | .val => r = single x.val (.val x.val)
  | @Atom.eqIdx _ _ _ _ _ d =>
    r = single (decide (d.address x.1 = d.address x.2)) (.eqIdx (d.address x.1) (d.address x.2))
  | @Atom.member _ _ _ _ _ d =>
    r = single (d.encode x.1 x.2) (.read (d.address x.2))
  | @Atom.view _ _ _ _ _ d => retype d.encode x r
  | .pack t => retype t.unpack x r
  | .unpack t => retype t.pack x r
  | .pairL => r = single x.1 .project
  | .pairR => r = single x.2 .project
  | .left => r = single (.inl x) .tag
  | .right => r = single (.inr x) .tag
  | .no => r = single none .tag
  | .yes => r = single (some x) .tag
  | .skip => r = single x .move
  | .read d => r = single (x.1 x.2) (.read (d.address x.2))

end FastLDMI.Audit.Matoya
