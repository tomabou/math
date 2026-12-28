import GMP.Execution.Expression

/-! # Every scalar expression has a term with no cost annotations and a primitive trace -/

namespace GMP.Execution

open GMP.Cost

variable {F X Y Z W : Type} [Field F] [DecidableEq F]

def Term.measured (e : Term F X Y) (x : X) := erase (e.eval x)

theorem term_compile {p : X → Run Y} (h : Expr F p) :
    ∃ e : Term F X Y, e.measured = p := by
  induction h with
  | value s v => exact ⟨.value s v,rfl⟩
  | idx f l r =>
    cases f with
    | lt => exact ⟨.idx .lt l r,rfl⟩
    | le => exact ⟨.idx .le l r,rfl⟩
    | eq => exact ⟨.idx .eq l r,rfl⟩
    | add => exact ⟨.idx .add l r,rfl⟩
    | sub => exact ⟨.idx .sub l r,rfl⟩
    | mul => exact ⟨.idx .mul l r,rfl⟩
    | div => exact ⟨.idx .div l r,rfl⟩
    | mod => exact ⟨.idx .mod l r,rfl⟩
  | field f l r =>
    cases f with
    | add => exact ⟨.field .add l r,rfl⟩
    | sub => exact ⟨.field .sub l r,rfl⟩
    | mul => exact ⟨.field .mul l r,rfl⟩
    | div => exact ⟨.field .div l r,rfl⟩
  | isZero v => exact ⟨.zero v,rfl⟩
  | neg v => exact ⟨.neg v,rfl⟩
  | conj v w => exact ⟨.conj v w,rfl⟩
  | disj v w => exact ⟨.disj v w,rfl⟩
  | read s v i d => exact ⟨.read s v i d,rfl⟩
  | sparseRead => exact ⟨.sparse,funext Table.read_eq⟩
  | size v => exact ⟨.size v,rfl⟩
  | branch _ _ _ b a c =>
    obtain ⟨i,rfl⟩ := b
    obtain ⟨p,rfl⟩ := a
    obtain ⟨q,rfl⟩ := c
    exact ⟨.branch i p q,funext fun x => erase_choose (i.eval x)
      (fun _ => p.eval x) (fun _ => q.eval x)⟩
  | bind _ _ a b =>
    obtain ⟨p,rfl⟩ := a
    obtain ⟨q,rfl⟩ := b
    exact ⟨.bind p q,funext fun x => erase_join (p.eval x) (fun y => q.eval (x,y))⟩
  | input v _ a =>
    obtain ⟨p,rfl⟩ := a
    exact ⟨.input v p,rfl⟩

end GMP.Execution
