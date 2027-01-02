import NR53.EchoGrid
import NR53.PopulationCost

/-! Every equation uses only scalar comparisons and at most two entries of the physical table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.EchoCheck
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {x : X → Data F} {w : X → Motion} {i j : X → ℕ} {z : X → MapData F}

theorem apartN (a : Fixed F i) (b : Fixed F j) :
    Fixed F (fun t => decide (i t ≠ j t)) :=
  (a.eq b).neg.congr (fun t => by simp)

theorem smallerZ {r s : X → ℤ} (a : Fixed F r) (b : Fixed F s) :
    Fixed F (fun t => decide (r t < s t)) :=
  (b.le a).neg.congr (fun t => Bool.eq_iff_iff.mpr (by simp))

theorem yesAnd {p q : X → Prop} [DecidablePred p] [DecidablePred q]
    (a : Fixed F (fun t => decide (p t))) (b : Fixed F (fun t => decide (q t))) :
    Fixed F (fun t => decide (p t ∧ q t)) :=
  (a.both b).congr (fun _ => by simp)

end NR53.Front.EchoCheck
