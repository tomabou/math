import GMP.Common.Basic

/-!
# A change of generators on direct scan slots

This is the specification of the virtual labels. No algorithm has
to compute the change matrix or search for its inverse. A prefix
lookup will produce its original-coordinate image.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

def Switch (x : Node n m) (i : ℕ) :=
  t.Listed x ∧ k < h.level x ∧ h.family.keep k i ∧ h.exposedHere i x

noncomputable def proposed (x : Node n m) : SignalSpace n m :=
  if p : ∃ i, h.Switch x i then h.bundle p.choose x else atom x

theorem proposed_eq (on : h.Switch x i) : h.proposed x = h.bundle i x := by
  have e : ∃ j, h.Switch x j := ⟨i,on⟩
  obtain ⟨_,_,keep,here⟩ := e.choose_spec
  rw [proposed,dite_eq_left e,h.direct_unique keep here on.2.2.1 on.2.2.2]

def Combine (V : Node n m → SignalSpace n m) (x : Node n m) :=
  ∃ y, h.Together x y ∧ atom x = V x + V y

structure ChangeOfBasis (V : Node n m → SignalSpace n m) : Prop where
  one : ∀ x, V x x = 1
  share : ∀ x y, V x y ≠ 0 → h.Together x y
  split : ∀ x, atom x = V x ∨ h.Combine V x

theorem unchanged : h.ChangeOfBasis atom := by
  refine ⟨fun _ => ite_eq_left rfl,?_,fun _ => .inl rfl⟩
  intro x y nz
  obtain rfl : x = y := by simpa [atom] using nz
  exact h.together_self x

/-- Also defined on proof-level tables that have no execution history. -/
noncomputable def unitBasis : Node n m → SignalSpace n m :=
  if h.ChangeOfBasis h.proposed then h.proposed else atom

theorem basis_ok : h.ChangeOfBasis h.unitBasis := by
  rw [unitBasis]
  split
  · assumption
  exact h.unchanged

theorem low_basis (le : h.level x ≤ k) : h.unitBasis x = atom x := by
  have no : ¬ ∃ i, h.Switch x i := by
    rintro ⟨_,_,high,_⟩
    exact high.not_ge le
  rw [unitBasis]
  split
  · rw [proposed,dite_eq_right no]
  rfl

end GMP.Panels.FrozenChart
