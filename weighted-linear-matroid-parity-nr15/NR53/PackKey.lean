import NR53.PackSlots
import NR53.ExtractFit

/-! Decode each terminal option from the returned ordinary mask. Every unassigned coordinate has a disabled selector. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Rack Recovery Recovery.Extract
variable {g : Grid F}
namespace Ready
variable (h : Ready x R S)
include h
theorem keys (o : (x.loom g).Index h.fan) {b : Book.Argument F}
    (s : Book.size b = x.n) (k : Book.selector b = x.positions (x.loom g).k) :
    Keys (x:=x.loom g) (d:=h.fan) b (h.rack o) := by
  refine ⟨s,?_,?_,?_,?_⟩
  · intro i; rw [k]; exact h.shared_position i _
  · intro i; rw [k]; exact h.pair_position i _
  · intro i; rw [k]; exact h.unit_position _
  · intro i a t
    have v : R.ofAxis i ∉ S := by
      intro m
      rcases (h.scope.full i).mp m with ⟨j,b⟩|⟨j,b⟩
      · exact a j b
      exact t (.inl j) b
    have u : ¬ x.unitTest i.val = true := by
      intro w
      obtain ⟨j,e⟩ := x.listed_units.onto i w
      obtain ⟨l,y⟩ := (x.loom g).position_bij.2 j
      apply t (.inr l)
      exact (congrArg x.listed_units.atId y).trans e
    rw [k,Board.positions,tab_in _ _ i.isLt,Board.slot,ite_eq_right (mt (h.live _).mp v),
      ite_eq_right u]

end Ready

end NR53.Packing
