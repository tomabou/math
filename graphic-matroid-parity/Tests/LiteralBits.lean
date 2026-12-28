import GMP.Constants.Syntax
import Mathlib.Data.ZMod.Basic

/-!
# Information in a readable literal

At the field of the public theorem every admitted literal can be written
down with one bit per scalar position. This includes fixed products of
arbitrary depth. The decoder is a specification of information content.
The literal compiler charges arithmetic for larger index constants.
-/

namespace GMP.Execution.Constants.LiteralBits

open ScalarTrace

abbrev Form := Format (ZMod 2) false

def encode {X : Type} : Form X → X → List Bool
  | .unit, _ => [false]
  | .index, i => [decide (i = 1)]
  | .bit, b => [b]
  | .field, f => [decide (f = 1)]
  | .pair d e, x => encode d x.1 ++ encode e x.2

def decode {X : Type} : Form X → List Bool → X
  | .unit, _ => ()
  | .index, w => if w.headD false then 1 else 0
  | .bit, w => w.headD false
  | .field, w => if w.headD false then 1 else 0
  | .pair d e, w => (decode d (w.take d.width),decode e (w.drop d.width))

theorem width {X : Type} : ∀ (d : Form X) (x : X), (encode d x).length = d.width
  | .unit, _ => by simp [encode,Format.width]
  | .index, _ => by simp [encode,Format.width]
  | .bit, _ => by simp [encode,Format.width]
  | .field, _ => by simp [encode,Format.width]
  | .pair d e, x => by rw [encode,List.length_append,width d,width e,Format.width]

/-- The compiler's syntactic check succeeds exactly when the one-bit
encoding of each scalar position preserves the original literal. -/
theorem exact_iff {X : Type} : ∀ (d : Form X) (x : X),
    fields d x = [] ↔ decode d (encode d x) = x
  | .unit, _ => by simp [fields,encode,decode]
  | .index, i => by
    by_cases h : i = 1
    · subst i
      simp [fields,encode,decode]
    · simp [fields,encode,decode,h]
      omega
  | .bit, _ => by simp [fields,encode,decode]
  | .field, f => by
    have hz : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    rcases hz f with rfl | rfl <;> simp [fields,encode,decode]
  | .pair d e, x => by
    rw [fields,List.append_eq_nil_iff,encode,decode,List.take_left' (width d x.1),
        List.drop_left' (width d x.1),exact_iff d,exact_iff e]
    rw [Prod.ext_iff]

variable {X Y : Type}

/-- Inspect each occurrence, including dead arms and projected fields. -/
def View {X Y : Type} : ReadView (ZMod 2) X Y → Prop
  | .arg => True
  | .lit d x => (encode d x).length = d.width ∧ decode d (encode d x) = x
  | .fst v | .snd v => View v
  | .pair p q | .comp p q => View p ∧ View q

def Move {X Y : Type} : Transfer (ZMod 2) X Y → Prop
  | .arg | .fst | .snd | .swap | .assoc | .unassoc => True
  | .save _ v | .take _ v => View v
  | .split a b | .comp a b => Move a ∧ Move b

def Expression {X Y : Type} : ScalarTerm (ZMod 2) X Y → Prop
  | .value _ v | .zero v | .neg v | .size v => View v
  | .idx _ a b | .field _ a b | .conj a b | .disj a b => View a ∧ View b
  | .read _ a i u => View a ∧ View i ∧ View u
  | .sparse => True
  | .branch t p q => Expression t ∧ Expression p ∧ Expression q
  | .bind p q => Expression p ∧ Expression q
  | .input v p => View v ∧ Expression p

def All {X Y : Type} : Code (ZMod 2) X Y → Prop
  | .value v => Move v
  | .observe t => Expression t
  | .input v p => Move v ∧ All p
  | .output p v => All p ∧ Move v
  | .frame p => All p
  | .branch t p q => Expression t ∧ All p ∧ All q
  | .bind t p => Expression t ∧ All p
  | .invoke _ v p q => View v ∧ All p ∧ All q
  | .pipe p q => All p ∧ All q
  | .alloc _ n u | .extend _ n u => View n ∧ View u
  | .update _ a i u | .store _ a i u => Move a ∧ View i ∧ View u
  | .reserve | .sparseWrite | .fresh _ | .append _ | .exchange _ => True
  | .loop n p | .untilFlag n p => View n ∧ All p

theorem view_iff (v : ReadView (ZMod 2) X Y) : view v = [] ↔ View v := by
  induction v <;> simp [view,View,exact_iff,width, *]

theorem move_iff (p : Transfer (ZMod 2) X Y) : transfer p = [] ↔ Move p := by
  induction p <;> simp [transfer,Move,view_iff, *]

theorem term_iff (t : ScalarTerm (ZMod 2) X Y) : term t = [] ↔ Expression t := by
  induction t <;> simp [term,Expression,view_iff, *]

theorem all_iff (p : Code (ZMod 2) X Y) : literals p = [] ↔ All p := by
  induction p <;> simp [literals,All,term_iff,move_iff,view_iff, *]

end GMP.Execution.Constants.LiteralBits
