import NR53.PinQueueShadow

/-! All reads from the original immutable archive use only a fixed number of scalar operations and cell accesses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Splitter
open Roll Finset Rapid PriorityTree PriorityTree.Index
open Front
open scoped Classical
variable {F : Type} [Field F] {n i j q k H d : ℕ} {z w : Layer F}
  {s t : Finset ℕ} {r : Row} {R : PriorityTree.Index.Table} {ι : Type*} {X : Type}
open Front.Pile
variable {v : View F} {A : X → View F} {J : X → ℕ} {B : X → PriorityTree.Index.Table} {T : ι → ℝ}

variable [DecidableEq F]

theorem fixed_pile (p : Fixed F A) (y : Fixed F J) :
    Fixed F (fun x => pile (A x) (J x)) :=
  fixed_slice (p.snd.snd.snd.snd.get y) p.snd.fst

theorem fixed_center (p : Fixed F A) (y : Fixed F J) :
    Fixed F (fun x => pin (A x) (J x)) :=
  fixed_pin (p.snd.snd.snd.snd.get y) (p.snd.snd.fst.snd.fst.get y) p.snd.fst

theorem fixed_price (p : Fixed F A) (y : Fixed F J) :
    Fixed F (fun x => price (A x) (J x)) := by
  have z := p.snd.snd
  have b := fixed_cash (z.snd.snd.get y) y (z.fst.snd.fst.get y) (z.snd.fst.get y)
  exact b.minus (fixed_cash (fixed_pile p y) y (fixed_center p y) (.int 0))

theorem fixed_lower (p : Fixed F A) (y : Fixed F J) :
    Fixed F (fun x => lower (A x) (J x)) :=
  p.fst.pair (y.pair p.snd.snd)

theorem fixed_cap {I : X → ℕ} (x : Fixed F I) (y : Fixed F J) :
    Fixed F (fun u => min (I u) (J u)) := by
  apply ((x.lt y).branch x y).congr
  intro i
  by_cases h : I i < J i
  · simp [h,min_eq_left h.le]
  simp [h,min_eq_right (le_of_not_gt h)]

end NR53.Phys.Reader.Collect.Splitter
