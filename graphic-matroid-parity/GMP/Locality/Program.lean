import GMP.Locality.Loops
import GMP.Locality.Rows

/-!
# Agreement on few positions determines the complete scalar trace

The proof works directly with the given evaluation, including its
read-only terms, saved context, loop bodies and returned references.
-/

namespace GMP.Execution.Locality

open Ownership Ownership.Layout ScalarTrace

variable {F X Y : Type} [Field F] [DecidableEq F]

theorem program (all : Visible F) {a : Layout F X} {b : Layout F Y}
    {p : Code F X Y} (h : Typed p a b) : Supported all a b p.eval := by
  induction h with
  | value v => exact .fixed fun r => ⟨Agree.move v r,rfl⟩
  | observe h => exact (scalar h).implies _
  | @input X Y Z a b c v q h _ ih =>
    exact ih.input (f := v.run) (fun r => Agree.move h r)
  | @output X Y Z a b c p v _ h ih =>
    exact ih.output (f := v.run) (fun r => Agree.move h r)
  | frame _ ih => exact ih.frame
  | branch h _ _ l r => exact Supported.branch (scalar h) l r
  | @bind X Y Z a c p q h _ ih =>
    exact ((scalar h).implies (plain (resultFormat p))).bind ih
  | @invoke X W Y Z a b c d v p q h _ _ lhs rhs =>
    exact (lhs.input (f := v.run) (fun r => Agree.view h r)).bind rhs
  | pipe _ _ l r => exact l.pipe r
  | alloc n v =>
    apply Supported.fixed
    intro t x y r
    simp only [Code.eval,Agree.index n r,Agree.scalar _ (Agree.view v r)]
    exact ⟨.refl _ _,trivial⟩
  | extend n v =>
    apply Supported.fixed
    intro t x y r
    simp only [Code.eval,post,Agree.index n r,Agree.scalar _ (Agree.view v r)]
    exact ⟨r.pair (.refl _ _),trivial⟩
  | update m i v =>
    apply Supported.fixed
    intro t x y r
    simp only [Code.eval,post,ScalarTrace.set,Format.access_eq,Agree.index i r]
    have u := Agree.move m r
    exact ⟨u.left.pair (u.right.write (Agree.view v r) _),trivial⟩
  | store m i v =>
    apply Supported.fixed
    intro t x y r
    simp only [Code.eval,ScalarTrace.set,Format.access_eq,Agree.index i r]
    exact ⟨(Agree.move m r).write (Agree.view v r) _,trivial⟩
  | reserve =>
    apply Supported.fixed
    intro t x y r
    have eq : x = y := r
    subst y
    exact ⟨.refl _ _,rfl⟩
  | sparseWrite =>
    apply Supported.fixed
    intro t x y r
    have eq : x = y := Prod.ext r.left (Prod.ext r.right.left r.right.right)
    subst y
    exact ⟨.refl _ _,rfl⟩
  | fresh =>
    apply Supported.fixed
    intro t x y _
    exact ⟨.refl _ _,rfl⟩
  | append => exact append _
  | exchange => exact exchange _
  | @loop X a n p v _ ih =>
    exact Supported.parameter (p := fun i => repeatFrom p.eval i 0) v
      (fun i => ih.iterations i 0)
  | @untilFlag X a n p v _ ih =>
    exact Supported.parameter (p := fun i => stopFrom p.eval i 0) v
      (fun i => ih.stop i 0)

end GMP.Execution.Locality
