import RCore

/-! # Charged expression evaluation

One argument reference, literal or empty buffer costs one instruction.
Each application evaluates both operands and issues one word primitive.
This includes a single indexed read, push or size query, a projection,
pair or address constructor, a Boolean operation or comparison, and
each arithmetic operation on indices. Thus a packed address expression
pays for every product, quotient, remainder and offset in its syntax.

A composition transfers its intermediate word once. A selection reads
a flag and dispatches once, then evaluates only the chosen alternative.
Pairs and arrays are represented by handles. The semantics count word
instructions, independently of memory management in a host language.
-/

set_option autoImplicit false
namespace SymbolicRank.Indexed.TermTree

/-- The value and the number of word instructions used to compute it. -/
def exec : TermTree → Word → Word × ℕ
  | .arg, x => (x,1)
  | .lit n, _ => (.num n.val,1)
  | .zero, _ => (.wire 0,1)
  | .one, _ => (.wire 1,1)
  | .empty, _ => (.vec #[],1)
  | .apply op a b, x =>
    let u := a.exec x
    let v := b.exec x
    (op.compute u.1 v.1,1 + u.2 + v.2)
  | .select b a c, x =>
    let p := b.exec x
    let r := if p.1.bool then a.exec x else c.exec x
    (r.1,2 + p.2 + r.2)
  | .compose f g, x =>
    let v := g.exec x
    let u := f.exec v.1
    (u.1,1 + v.2 + u.2)

theorem exec_spec (t : TermTree) (env : Word) :
    (t.exec env).1 = t.eval env ∧ (t.exec env).2 ≤ t.factor := by
  induction t generalizing env with
  | arg | lit | zero | one | empty => exact ⟨rfl,le_rfl⟩
  | apply op a b ia ib =>
    obtain ⟨ha,ca⟩ := ia env
    obtain ⟨hb,cb⟩ := ib env
    simp only [exec,eval,factor,ha,hb]
    exact ⟨trivial, Nat.add_le_add (Nat.add_le_add_left ca _) cb⟩
  | select b a c ib ia ic =>
    obtain ⟨hb,cb⟩ := ib env
    simp only [exec,eval,factor,hb]
    split
    · exact ⟨(ia env).1,Nat.add_le_add (Nat.add_le_add_left cb _)
        ((ia env).2.trans (le_max_left _ _))⟩
    · exact ⟨(ic env).1,Nat.add_le_add (Nat.add_le_add_left cb _)
        ((ic env).2.trans (le_max_right _ _))⟩
  | compose f g iff ig =>
    obtain ⟨hg,cg⟩ := ig env
    simp only [exec,eval,factor,hg]
    exact ⟨(iff _).1,Nat.add_le_add (Nat.add_le_add_left cg _) (iff _).2⟩

end SymbolicRank.Indexed.TermTree

namespace SymbolicRank.Indexed.Term

/-- Execution still visits the syntax on the chosen path. Only the
computation of the upper bound uses the stored factor. -/
def exec (t : Term) (env : Word) : Word × ℕ := t.tree.exec env

theorem exec_spec (t : Term) (env : Word) :
    (t.exec env).1 = t.eval env ∧ (t.exec env).2 ≤ t.factor := by
  rw [t.factor_eq]
  exact t.tree.exec_spec env

end SymbolicRank.Indexed.Term
