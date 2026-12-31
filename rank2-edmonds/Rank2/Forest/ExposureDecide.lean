import Rank2.Forest.ExposureTrail

/-! Elementary tests on named sites and the two endpoint
exclusions used at the leaves of the descent. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n b c f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

variable {G : Roads m} {q : Game m} {P Q : Claim m}


def edge (x y : Fin m) : Claim m := fun _ _ W => Edge W x y
def large (x y : Fin m) : Claim m := fun _ _ W => defect W x y ≠ 0
def bad (x r u t : Fin m) : Claim m := fun _ _ W => ¬FitsCells W x r u t
def fits (x r u t : Fin m) : Claim m := fun _ _ W => FitsCells W x r u t
def corner (x r u t k l : Fin m) : Claim m := fun _ _ W => Corner W x r u t k l
def neg (P : Claim m) : Claim m := fun K _ W => ¬P K W

namespace Rules
variable (h : Rules G q)
include h

theorem testEdge (x y : Fin m)
    (yes : q i b (add P (edge x y))) (no : q i b (add P (neg (edge x y)))) :
    q i (1+b) P := h.branch (.edge x y) (edge x y) (fun _ => Iff.rfl) yes no

theorem testLarge (x y : Fin m)
    (yes : q i b (add P (large x y))) (no : q i b (add P (neg (large x y)))) :
    q i (1+b) P := h.branch (.large x y) (large x y) (fun _ => Iff.rfl) yes no

theorem testArc (x r u t : Fin m)
    (he : LeadsTo P (edge x r))
    (yes : q i b (add P (bad x r u t))) (no : q i b (add P (fits x r u t))) :
    q i (1+b) P := by
  apply h.branch (.arc x r u t) (fun _ _ W => Edge W x r ∧ ¬FitsCells W x r u t)
    (fun _ => Iff.rfl)
  · exact h.infer (fun e => ⟨e.1,e.2.2⟩) yes
  exact h.infer (fun e => ⟨e.1,not_not.mp (fun f => e.2 ⟨he e.1,f⟩)⟩) no

theorem noRow (x r t : Fin m) (he : LeadsTo P (edge x r))
    (hn : LeadsTo P (bad x r x t)) : q i (1+b) P := by
  apply h.check (Trio x r t)
  exact h.impossible x (fun e => hn e.1
    (Good.row_self e.2 (x := 0) (r := 1) (he e.1) 2))

theorem noCol (x r u : Fin m) (he : LeadsTo P (edge x r))
    (hn : LeadsTo P (bad x r u r)) : q i (1+b) P := by
  apply h.check (Trio x r u)
  exact h.impossible x (fun e => hn e.1
    (Good.col_self e.2 (x := 0) (r := 1) (he e.1) 2))

end Rules
end Rank2.Expose.Play

