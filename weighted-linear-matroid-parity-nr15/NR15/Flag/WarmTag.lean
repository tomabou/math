import NR15.Flag.AuxComplete
import NR15.Flag.TagBatch
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag
open NR53 NR15.Run NR15.Flag.Numerical NR15.Flag.Ordered NR15.Root
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m : ℕ}

namespace TagTree
variable {A B C : Array}

theorem Agrees.trans (g : Agrees A B n) (u : Agrees B C m) (h : n ≤ m) :
    Agrees A C n := fun i w => (u i (w.trans_le h)).trans (g i w)

theorem Agrees.small (g : Agrees A B n) (h : m ≤ n) :
    Agrees A B m := fun i w => g i (w.trans_le h)

theorem fixed_add {p : (ℕ × Mem Ids) × Mem ℕ}
    (e : Agrees (add (p,n,A)) B (n+p.1.1)) :
    add (p,n,B) = B := by
  funext i
  by_cases h : ∃ j < p.1.1, n+j = i
  · obtain ⟨j,t,rfl⟩ := h
    have a := placed (x:=(p,n,B)) (i:=j) t
    exact a.trans ((placed (x:=(p,n,A)) (i:=j) t).symm.trans
      (e (n+j) (Nat.add_lt_add_left t _)).symm)
  exact scatter_off fun j w s => h ⟨j,w,s.symm⟩

end TagTree
namespace Aux.Core

variable {Z B : TagTree.Array} {a : Roster.Sheet F}
    {μ : Mem ℕ}

theorem congruent (e : TagTree.Agrees (block a n μ Z m).2.2 B
    (n+Bundle.count (block a n μ Z m).1)) :
    block a n μ B m = ((block a n μ Z m).1,(block a n μ Z m).2.1,B) :=
  Prod.ext rfl (Prod.ext rfl (TagTree.fixed_add e))

end Aux.Core
end NR15.Flag
