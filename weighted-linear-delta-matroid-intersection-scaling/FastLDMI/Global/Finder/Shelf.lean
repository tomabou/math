import FastLDMI.Global.Finder.Board

/-! # Stacking disjoint child boards and prescribing all live probes -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}


structure Shelf (h : Heads g) (K : Type) [Field K] where
  item : ∀ i, Record (Part g i) K
  valid : ∀ i, Board (h i) (item i)

namespace Shelf
variable (s : Shelf h K)

abbrev Label (s : Shelf h K) (i : G) := ↥(s.item i).indices

def flags : Flags (Part g) (Ports h K) s.Label := fun i => (s.valid i).flag

def slots : Slots V :=
  ⟨Port.hub h,paste g (fun i => (s.item i).indices),joinV g (fun i => (s.item i).height)⟩

def rows : Matrix V V K :=
  Matrix.of (joinV g (fun i u => loneV g i ((s.item i).vector u)))

variable {i : G}

theorem usable (v : Part g i) : v.val ∈ s.slots.usable ↔ v ∈ (s.item i).indices := by
  change v.val ∈ paste g (fun i => (s.item i).indices) ↔ _
  rw [← mem_cut (x := v),cut_paste]

theorem height (v : Part g i) : s.slots.height v = (s.item i).height v :=
  congrFun (atV_joinV g (fun i => (s.item i).height) i) v

theorem row (v : Part g i) : s.rows v.val = loneV g i ((s.item i).vector v) :=
  congrFun (atV_joinV g (fun i u => loneV g i ((s.item i).vector u)) i) v

theorem valid_slots : s.slots.Valid := by
  constructor
  · exact fun i => Port.hub_at h (h (g i))
  · exact fun i => (s.usable _).mpr (s.valid (g i)).center
  · intro i e
    let v : Part g (g i) := ⟨i,rfl⟩
    rw [show s.slots.height i = _ from s.height v,(s.valid _).zero v ((s.usable v).mp e)]
    exact Subtype.ext_iff
  intro i e v j
  let y : Part g (g i) := ⟨i,rfl⟩
  obtain ⟨w,z,l⟩ := (s.valid _).packed y ((s.usable y).mp e) v
    (j.trans_eq (s.height y))
  exact ⟨w,(s.usable _).mpr z,Port.hub_at h w,(s.height _).trans l⟩

theorem ordered (p : ∀ i, Board.ordered (s.item i)) : s.slots.Ordered := by
  intro i a j b e r
  let u : Part g (g i) := ⟨i,rfl⟩
  let v : Part g (g i) := ⟨j,((Port.hub_eq h).mp e).symm⟩
  exact congrArg Subtype.val (p _ ((s.usable u).mp a) ((s.usable v).mp b)
    ((s.height u).symm.trans (r.trans (s.height v))))

theorem free : Free s.rows s.slots.usable := by
  intro y
  choose r p using fun i => (s.valid i).free (atV g i y)
  refine ⟨joinV g r,fun i e => ?_⟩
  let v : Part g (g i) := ⟨i,rfl⟩
  rw [show s.rows i = _ from s.row v,dot_lone,atV_joinV]
  exact p _ v ((s.usable v).mp e)

theorem no_inside (off : ∀ i j, g i = g j → B i j = 0)
    (i j : V) (e : s.slots.hub i = s.slots.hub j) : gram s.rows B i j = 0 := by
  have same := (Port.hub_eq h).mp e
  let u : Part g (g i) := ⟨i,rfl⟩
  let v : Part g (g i) := ⟨j,same.symm⟩
  change s.rows i ⬝ᵥ B *ᵥ s.rows j = _
  rw [show s.rows i = _ from s.row u,show s.rows j = _ from s.row v,dot_lone]
  apply sum_eq_zero
  intro w _
  apply mul_eq_zero_of_right
  change B w.val ⬝ᵥ loneV g (g i) _ = _
  rw [dotProduct_comm,dot_lone]
  apply sum_eq_zero
  exact fun x _ => mul_eq_zero_of_right _ (off _ _ (w.property.trans x.property.symm))

end Shelf

end
end FastLDMI.Global.Finder
