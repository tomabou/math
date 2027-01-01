import FastLDMI.Window.Foil.Hide

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Foil
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m d : V → V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K}
open Queue

/-- The same row operation in its forward and reverse directions. -/
def slot (c : Bool) (C : Finset V) (h : V) (f : V → K) : Queue.Slot V K :=
  ⟨h,C,fun j => if c then f j - (if h = j then 1 else 0)
      else (if h = j then 1 else 0) - f j,c⟩

structure Row (C : Finset V) (h : V) (f : V → K) : Prop where
  member : h ∈ C
  unit : f h = 1
  supported : ∀ i, f i ≠ 0 → i ∈ C

namespace Row
variable (u : Row C h f)
include u

theorem legal (c : Bool) : (slot c C h f).legal := by
  refine ⟨u.member,by simp [slot,u.unit],?_⟩
  intro j n
  by_cases p : h = j
  · exact p ▸ u.member
  apply u.supported
  intro e
  exact n (by simp [slot,p,e])

omit u [Fintype V] in
theorem rise (C : Finset V) (h : V) (f : V → K) :
    (slot true C h f).forward = fan h f := by
  ext i j
  by_cases p : i = h
  · subst i;rw [fan,updateRow_self]
    simp [slot,Slot.forward,one_apply]
  rw [fan,updateRow_ne p]
  simp [slot,Slot.forward,p]

omit u [Fintype V] in
theorem fall (C : Finset V) (h : V) (f : V → K) :
    (slot false C h f).back = fan h f := by
  ext i j
  by_cases p : i = h
  · subst i;rw [fan,updateRow_self]
    simp [slot,Slot.back,one_apply]
  rw [fan,updateRow_ne p]
  simp [slot,Slot.back,p]

theorem descending : (slot false C h f).forward = (fan h f)⁻¹ := by
  have e := Queue.Slot.inverse (u.legal false)
  rw [fall] at e
  rw [←e,Matrix.nonsing_inv_nonsing_inv _ (Queue.Slot.unit (u.legal false))]

theorem ascending : (slot true C h f).back = (fan h f)⁻¹ := by
  rw [← Queue.Slot.inverse (u.legal true),rise]

theorem high (a : Alt B) : (slot true C h f).effect true B = Table.inBasis (fan h f) B := by
  rw [Queue.Slot.both _ a,u.ascending]
  rfl

end Row

theorem Gate.row (u : Gate P Y C h l f x o) : Row C h (strip C f) :=
  ⟨u.left,u.peel.ready.unit,supported⟩

end Foil

end
end FastLDMI.Gliding
