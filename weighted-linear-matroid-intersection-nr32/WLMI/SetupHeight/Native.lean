import WLMI.SetupHeight.ThreadMachine
import WLMI.SetupHeight.BaseCalls

/-! # Interpreting the solver's common operand condition directly over the rationals -/
noncomputable section
namespace WLMI.ThreadBits
open History BodyHeight PivotBits.TraceCheck TallBits
open Twin (Link Instruction Tree Value tree)

def nativeMachine : Machine ℚ where
  g := Height.rational
  link := eqQ
  safe := OK
  out := BodyHeight.out
  small := Small
  mono := OK.mono
  free := PivotBits.TraceCheck.free
  seq := PivotBits.TraceCheck.seq
  pair := PivotBits.TraceCheck.pair
  branch := PivotBits.TraceCheck.branch
  table := PivotBits.TraceCheck.table
  fold_all := PivotBits.TraceCheck.fold_all
  out_seq := BodyHeight.out_seq
  out_pair := BodyHeight.out_pair
  out_branch := BodyHeight.out_branch
  out_atom := fun {o x} _ => BodyHeight.out_atom o x
  repr := fun {X Y f t p I J} h x => TallBits.build_out p h x
  zero := by intro x; rw [out_atom]; exact (Twin.includeScalar_self _).symm
  one := by intro x; rw [out_atom]; exact (Twin.includeScalar_self _).symm
  add := by
    intro x y
    simp only [out_atom,eqQ,Twin.base,Twin.includeScalar_self]
    rfl
  sub := by
    intro x y
    simp only [out_atom,eqQ,Twin.base,Twin.includeScalar_self]
    rfl
  bound := by
    intro P k x h hx
    simp only [eqQ,Twin.base,Twin.includeScalar_self]
    exact magnitude_le.mpr (h.reduced hx)
  invert := fun h => atom h
  multiply := fun h => atom (min_le_iff.mpr h)

end WLMI.ThreadBits
