import NR53.AlarmStack
import NR53.AlarmNextCost

/-! Realize the recursive child from an actual reader. The in-range condition is used to type the lookup. No membership predicate or feasibility proof is needed as input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c l d : ℕ}
variable {x : I → X} {u : X → Plan} {R : I → Addr → Bool}

attribute [local irreducible] point discard limit
theorem nextAt_paid (l : Fixed F u) (s : ∀ i, Sized (u (x i)))
    (w : ∀ i, Fits (u (x i)) (T i)) (y : Reader F x u R T) :
    Paid F (fun j : Interior x u => physical x j) (fun j => nextAt x u R j)
      (fun j => T j.val.1) := by
  let a (j : Interior x u) := physical x j.val
  let U (j : Interior x u) := T j.val.1
  have p := Fixed.var (F:=F) (X:=Frame X)
  have f := p.fst.seq l
  have v (j : Interior x u) : Fits (u (a j).1) (U j) := w _
  have t := point_paid (x:=a) f p.snd.fst v
  have b : Budget U := fun j => (v j).one
  have r := p.fst.paid a b
  unfold Reader at y
  have c := (r.pair t).seq (y.pull (fun j : Interior x u =>
    ⟨j.val.1,keyAt x u j.val,j.property⟩))
  have g := limit_paid (R:=fun j : Interior x u => R j.val.1) f p.snd.fst p.snd.snd v c
  have e := discard_point_paid f p.snd.fst (fun j => s _) v
  unfold nextAt keyAt
  exact r.pair (e.pair g)

end NR53.Alarm
