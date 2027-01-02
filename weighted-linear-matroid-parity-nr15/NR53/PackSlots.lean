import NR53.PackGrid
import NR53.Book

/-! Reverse positions of group variables, pure pairs and singleton bits in the actual mask. The same tables are also used in internal recovery pages. -/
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
def pureNum := Refine.last (fun i => x.owner (x.pure.2 i)) x.pure.1

def slot (k : ℕ) (i : ℕ) : Selector :=
  if x.live i then
    if x.busy i then (1,k+back x.shared i)
    else (1,k+x.shared.1+x.pureNum (x.owner i))
  else if x.unitTest i then (2,2*k+back x.units i) else (0,0)

def positions (k : ℕ) := tab (0,0) x.n (x.slot k)
end Board

namespace Ready
variable (h : Ready x R S)
include h

theorem pure_num (j : Fin x.pure.1) :
    x.pureNum (x.owner (x.sideTip j).val) = j.val := by
  let b := fun i => x.owner (x.pure.2 i)
  obtain ⟨e,t⟩ := Refine.last_mem b j.isLt
  let k := (⟨_,e⟩ : Fin x.pure.1)
  have m : x.owner (x.sideTip k).val = x.owner (x.sideTip j).val := t
  rw [h.owner,h.owner,Fin.val_inj,center_eq] at m
  exact congrArg Fin.val (h.uni_center m)

theorem pair_position (j : Fin x.pure.1 × Bool) (k : ℕ) :
    x.positions k (h.endpoints j).val = (1,k+x.shared.1+j.1.val) := by
  have e := h.pair_center j
  have p := (h.live _).mpr (show R.ofAxis (h.endpoints j) ∈ S from e.symm ▸ (h.lone j.1).1)
  have t : x.busy (h.endpoints j).val = false := by
    rw [← Bool.not_eq_true,h.busy,e,← h.busy,(h.lone _).2.1];decide
  rw [Board.positions,tab_in _ _ (h.endpoints j).isLt,Board.slot,p,t,
    h.owner,center_eq.mpr e,← h.owner,h.pure_num]
  rfl

theorem shared_position (j : Fin x.shared.1) (k : ℕ) :
    x.positions k (x.pos j).val = (1,k+j.val) := by
  rw [Board.positions,tab_in _ _ (x.pos j).isLt,Board.slot,(h.live _).mpr (h.solid j).1,
    (h.solid j).2,Board.pos,x.listed_shared.location];rfl

theorem unit_position {g : Grid F} (j : (x.loom g).Leftovers) :
    x.positions (x.loom g).k (h.solo j).val = (2,j.val.val) := by
  have m : x.unitTest (h.solo j).val = true := x.listed_units.hit ((x.loom g).position j)
  rw [Board.positions,tab_in _ _ (h.solo j).isLt,Board.slot,ite_eq_right
    (mt (h.live _).mp (h.solo_out j)),ite_eq_left m,solo,x.listed_units.location ((x.loom g).position j)]
  exact congrArg (fun k => ((2:ℕ),k)) (Nat.add_sub_of_le (Rack.single.mp j.property))

end Ready
end NR53.Packing
