import NR15.Tier.IaGrid
import NR53.PackKey
import NR53.Book

set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Rack Recovery Recovery.Extract
namespace Board
variable (x : Board)

def slot_lit (k : ℕ) (i : ℕ) : Selector :=
  if x.live i then
    if x.busy i then (1,k+back x.shared i)
    else (1,k+x.shared.1+x.pureNum (x.owner i))
  else if x.unitTest_lit i then (2,2*k+back x.units_lit i) else (0,0)

def positions_lit (k : ℕ) := tab (0,0) x.n (x.slot_lit k)
end Board

namespace Ready
variable (h : Ready x R S)
include h

theorem pair_position_lit (j : Fin x.pure.1 × Bool) (k : ℕ) :
    x.positions_lit k (h.endpoints j).val = (1,k+x.shared.1+j.1.val) := by
  have e := h.pair_center j
  have p := (h.live _).mpr (show R.ofAxis (h.endpoints j) ∈ S from e.symm ▸ (h.lone j.1).1)
  have t : x.busy (h.endpoints j).val = false := by
    rw [← Bool.not_eq_true,h.busy,e,← h.busy,(h.lone _).2.1];decide
  rw [Board.positions_lit,tab_in _ _ (h.endpoints j).isLt,Board.slot_lit,p,t,
    h.owner,center_eq.mpr e,← h.owner,h.pure_num]
  rfl

theorem shared_position_lit (j : Fin x.shared.1) (k : ℕ) :
    x.positions_lit k (x.pos j).val = (1,k+j.val) := by
  rw [Board.positions_lit,tab_in _ _ (x.pos j).isLt,Board.slot_lit,(h.live _).mpr (h.solid j).1,
    (h.solid j).2,Board.pos,x.listed_shared.location];rfl

theorem unit_position_lit {g : Grid F} (j : (x.bloom g).Leftovers) :
    x.positions_lit (x.bloom g).k (h.solo_lit j).val = (2,j.val.val) := by
  have m : x.unitTest_lit (h.solo_lit j).val = true := x.listed_units_lit.hit ((x.bloom g).position j)
  rw [Board.positions_lit,tab_in _ _ (h.solo_lit j).isLt,Board.slot_lit,ite_eq_right
    (mt (h.live _).mp (h.solo_out_lit j)),ite_eq_left m,solo_lit,x.listed_units_lit.location ((x.bloom g).position j)]
  exact congrArg (fun k => ((2:ℕ),k)) (Nat.add_sub_of_le (Rack.single.mp j.property))

variable {g : Grid F}
theorem keys_lit (o : (x.bloom g).Index h.fan) {b : Book.Argument F}
    (s : Book.size b = x.n) (k : Book.selector b = x.positions_lit (x.bloom g).k) :
    Keys (x:=x.bloom g) (d:=h.fan) b (h.rack_lit o) := by
  refine ⟨s,?_,?_,?_,?_⟩
  · intro i; rw [k]; exact h.shared_position_lit i _
  · intro i; rw [k]; exact h.pair_position_lit i _
  · intro i; rw [k]; exact h.unit_position_lit _
  · intro i a t
    have v : R.ofAxis i ∉ S := by
      intro m
      rcases (h.scope.full i).mp m with ⟨j,b⟩|⟨j,b⟩
      · exact a j b
      exact t (.inl j) b
    have u : ¬ x.unitTest_lit i.val = true := by
      intro w
      obtain ⟨j,e⟩ := x.listed_units_lit.onto i w
      obtain ⟨l,y⟩ := (x.bloom g).position_bij.2 j
      apply t (.inr l)
      exact (congrArg x.listed_units_lit.atId y).trans e
    rw [k,Board.positions_lit,tab_in _ _ i.isLt,Board.slot_lit,ite_eq_right (mt (h.live _).mp v),
      ite_eq_right u]

end Ready

end NR53.Packing

