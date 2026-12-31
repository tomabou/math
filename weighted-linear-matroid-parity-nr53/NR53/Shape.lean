import NR53.MergeFee
import NR53.Leaf
import NR53.Assemble

/-! Invariants at the beginning of an interval. Only a part which
has already become full can carry a nontrivial child computation. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical Stages
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge

variable {P : H → FamilyOut F I} {s : I → ℤ} {z : I → F}
  {w b : ℤ} {x y : Ext F (I → F)}

def NoInside (R : Hubs D H) (B : Matrix I I F) :=
  ∀ i j, R.ofAxis i = R.ofAxis j → B i j = 0

structure Shape (R : Hubs D H) (p s : I → ℤ) (P : H → FamilyOut F I) : Prop where
  real : ∀ k, Realizes p s (P k) (virtuals R k)
  place : ∀ k, Located (P k) {i | R.ofAxis i = k}

def Plain (E : R.Resolution) (p s : I → ℤ) (P : H → FamilyOut F I) :=
  ∀ k, ¬ E.full k → P k = leaves R p s k

omit [Fintype U] in
theorem Shape.start (o : ∀ i, s i % 2 = 1) : Shape R p s (leaves R p s) := by
  constructor
  · intro k; rw [leaves_set]; exact leaf_exposed o
  · intro k; exact leaf_place (j := R.hub k) (L := {i | R.ofAxis i = k}) (R.own k)

omit [Fintype U] in
theorem Shape.central (h : Shape R p s P) (o : ∀ i, s i % 2 = 1) : Central P := by
  intro i w b x y v
  have a := (h.real i).bound v
  exact a.1.central o a.2

namespace Guide
variable (g : Guide E) (a : g.Heads)

theorem held : g.toHead a.val = a := Subtype.ext a.property

theorem names (i : I) : g.toHead i = a ↔ E.together (R.ofAxis a.val) (R.ofAxis i) := by
  rw [← g.boss_axis,g.boss_iff]

theorem fibers : {k | g.boss k = a} = {k | E.together (R.ofAxis a.val) k} :=
  Set.ext (fun k => g.boss_iff k a)

theorem old_pin (v : ¬ E.full (R.ofAxis a.val)) : R.hub (R.ofAxis a.val) = a.val := by
  have e := a.property
  change g.who a.val = _ at e
  rwa [who,ite_eq_right v] at e

theorem hot_pin (v : E.full (R.ofAxis a.val)) : g.pin (R.ofAxis a.val) = a.val := by
  have e := a.property
  change g.who a.val = _ at e
  rw [who,ite_eq_left v] at e
  exact e

theorem clean (h : Alt B) (c : I → F) : NoInside (g.clusters B c h) (g.outside B) := by
  intro i j e
  rw [outside,of_apply,ite_eq_right (not_not.mpr (((g.aligned h).group i j).mp e))]

def born (h : Alt B) (P : H → FamilyOut F I) : FamilyOut F I :=
  parent g.unitResolution (R.ofAxis a.val) a.val (g.normLine (R.ofAxis a.val))
    (matrixForm h) P

def grow (h : Alt B) (p s : I → ℤ) (t : ℕ) (P : H → FamilyOut F I) : FamilyOut F I :=
  if E.full (R.ofAxis a.val) then g.born a h P
  else leaf F (g.advance p t) s a.val {i | g.toHead i = a}

end Guide
end NR53.Skew.Hubs
