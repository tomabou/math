import GMP.Execution.Terms
import GMP.Execution.Wiring

/-!
# Explicit read-only expressions

The value of a scalar expression comes from the same recursive
evaluation as its events. Each load of a product visits all fields.
The expression tree stores its finite views and formats as data.
-/

namespace GMP.Execution

open GMP.Cost ScalarTrace

variable {F X Y : Type}

inductive ScalarTerm (F : Type) : Type → Type → Type 1
  | value {X Y : Type} : Format F false Y → ReadView F X Y → ScalarTerm F X Y
  | idx {X Y : Type} : Index Y → ReadView F X ℕ → ReadView F X ℕ → ScalarTerm F X Y
  | field {X : Type} : Arithmetic → ReadView F X F → ReadView F X F → ScalarTerm F X F
  | zero {X : Type} : ReadView F X F → ScalarTerm F X Bool
  | neg {X : Type} : ReadView F X Bool → ScalarTerm F X Bool
  | conj {X : Type} : ReadView F X Bool → ReadView F X Bool → ScalarTerm F X Bool
  | disj {X : Type} : ReadView F X Bool → ReadView F X Bool → ScalarTerm F X Bool
  | read {X Y : Type} : Format F false Y → ReadView F X (Array Y) →
      ReadView F X ℕ → ReadView F X Y → ScalarTerm F X Y
  | sparse : ScalarTerm F (Sparse × ℕ) ℕ
  | size {X Y : Type} : ReadView F X (Array Y) → ScalarTerm F X ℕ
  | branch {X Y : Type} : ScalarTerm F X Bool → ScalarTerm F X Y → ScalarTerm F X Y →
      ScalarTerm F X Y
  | bind {X Y Z : Type} : ScalarTerm F X Y → ScalarTerm F (X × Y) Z → ScalarTerm F X Z
  | input {X Y Z : Type} : ReadView F X Y → ScalarTerm F Y Z → ScalarTerm F X Z

namespace ScalarTerm

variable [Field F] [DecidableEq F]

def eval {X Y : Type} : ScalarTerm F X Y → X → Log Y
  | .value _ v, x => pureVal (v.run x)
  | .idx f p q, x => f.run (p.run x) (q.run x)
  | .field f p q, x => f.run (p.run x) (q.run x)
  | .zero p, x => op .zeroTest (decide (p.run x = 0))
  | .neg p, x => op .logic (!p.run x)
  | .conj p q, x => op .logic (p.run x && q.run x)
  | .disj p q, x => op .logic (p.run x || q.run x)
  | .read d p i v, x => d.access .load ((p.run x)[i.run x]?.getD (v.run x))
  | .sparse, x => Table.read x
  | .size p, x => op .load (p.run x).size
  | .branch t p q, x => choose (t.eval x) (fun _ => p.eval x) (fun _ => q.eval x)
  | .bind p q, x => join (p.eval x) (fun y => q.eval (x,y))
  | .input v t, x => t.eval (v.run x)

/-- Forget the concrete representation of each fixed record. -/
def base {X Y : Type} : ScalarTerm F X Y → Term F X Y
  | .value a v => .value a.scalar v.valid
  | .idx f p q => .idx f p.valid q.valid
  | .field f p q => .field f p.valid q.valid
  | .zero p => .zero p.valid
  | .neg p => .neg p.valid
  | .conj p q => .conj p.valid q.valid
  | .disj p q => .disj p.valid q.valid
  | .read a p i v => .read a.scalar p.valid i.valid v.valid
  | .sparse => .sparse
  | .size p => .size p.valid
  | .branch t p q => .branch t.base p.base q.base
  | .bind p q => .bind p.base q.base
  | .input v t => .input v.valid t.base

theorem same (t : ScalarTerm F X Y) : Same t.base.eval t.eval := by
  induction t with
  | value | idx | field | zero | neg | conj | disj | sparse | size => exact Same.refl _
  | read s _ _ _ => exact ⟨_,s.positive,fun _ => read_le s _⟩
  | branch _ _ _ p q r => exact p.branch q r
  | bind _ _ p q => exact p.bind q
  | input v _ q => exact q.input v.run

omit [Field F] [DecidableEq F] in
theorem realize (t : Term F X Y) : ∃ s : ScalarTerm F X Y, s.base = t := by
  induction t with
  | value a r =>
    obtain ⟨u⟩ := readable a false
    obtain ⟨v,rfl⟩ := ReadView.realize r
    exact ⟨.value u v,rfl⟩
  | idx f l r =>
    obtain ⟨v,rfl⟩ := ReadView.realize l
    obtain ⟨w,rfl⟩ := ReadView.realize r
    exact ⟨.idx f v w,rfl⟩
  | field f l r =>
    obtain ⟨v,rfl⟩ := ReadView.realize l
    obtain ⟨w,rfl⟩ := ReadView.realize r
    exact ⟨.field f v w,rfl⟩
  | zero r =>
    obtain ⟨v,rfl⟩ := ReadView.realize r
    exact ⟨.zero v,rfl⟩
  | neg r =>
    obtain ⟨v,rfl⟩ := ReadView.realize r
    exact ⟨.neg v,rfl⟩
  | conj l r =>
    obtain ⟨v,rfl⟩ := ReadView.realize l
    obtain ⟨w,rfl⟩ := ReadView.realize r
    exact ⟨.conj v w,rfl⟩
  | disj l r =>
    obtain ⟨v,rfl⟩ := ReadView.realize l
    obtain ⟨w,rfl⟩ := ReadView.realize r
    exact ⟨.disj v w,rfl⟩
  | read a r i d =>
    obtain ⟨u⟩ := readable a false
    obtain ⟨p,rfl⟩ := ReadView.realize r
    obtain ⟨q,rfl⟩ := ReadView.realize i
    obtain ⟨v,rfl⟩ := ReadView.realize d
    exact ⟨.read u p q v,rfl⟩
  | sparse => exact ⟨.sparse,rfl⟩
  | size r =>
    obtain ⟨v,rfl⟩ := ReadView.realize r
    exact ⟨.size v,rfl⟩
  | branch _ _ _ a b c =>
    obtain ⟨p,rfl⟩ := a
    obtain ⟨q,rfl⟩ := b
    obtain ⟨r,rfl⟩ := c
    exact ⟨.branch p q r,rfl⟩
  | bind _ _ a b =>
    obtain ⟨p,rfl⟩ := a
    obtain ⟨q,rfl⟩ := b
    exact ⟨.bind p q,rfl⟩
  | input r _ a =>
    obtain ⟨v,rfl⟩ := ReadView.realize r
    obtain ⟨p,rfl⟩ := a
    exact ⟨.input v p,rfl⟩

end ScalarTerm
end GMP.Execution
