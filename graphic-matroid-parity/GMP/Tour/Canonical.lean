import GMP.Tour.Basis
import GMP.Time.Search.Roots

/-!
# Identifying the initial incidence dictionary

The completion selected by the reference singleton sweep agrees with
the maximum representative in each component. The ordinary pair and
singleton columns therefore give exactly the active physical slots of
the initial tour.
-/

namespace GMP.Tour

open UMP UMP.Augment UMP.Cover

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Selection m}
    {Z : Finset (Fin n)} {rows : Array Tree.Row}

def canonicalName (s : Selection m) (Z : Finset (Fin n)) :
    ((↥s × Bool) ⊕ ↥Z) → ℕ :=
  Sum.elim (fun x => Tree.slot (x.1.val,x.2)) (fun x => rootSlot m x.val)

theorem canonicalName_inj (s : Selection m) (Z : Finset (Fin n)) :
    Function.Injective (canonicalName s Z) := by
  rintro (⟨i,b⟩|x) (⟨j,d⟩|y) eq
  · have same := Tree.slot_injective (show Tree.slot (i.val,b) = Tree.slot (j.val,d) from eq)
    exact congrArg Sum.inl (Prod.ext (Subtype.ext (Prod.mk.inj same).1) (Prod.mk.inj same).2)
  · change Tree.slot (i.val,b) = 2*m+y.val.val at eq
    have := Tree.slot_lt (i.val,b)
    omega
  · change 2*m+x.val.val = Tree.slot (j.val,d) at eq
    have := Tree.slot_lt (j.val,d)
    omega
  change 2*m+x.val.val = 2*m+y.val.val at eq
  exact congrArg Sum.inr (Subtype.ext (Fin.ext (Nat.add_left_cancel eq)))

theorem canonical (chart : Tree.Chart G s rows)
    (complete : Completed G.matrix s (Blocks.active G.matrix s)) :
    Dictionary G (chartOn rows) (canonicalName s (Blocks.active G.matrix s)) complete.basis := by
  have h := embedded chart
  have active := Search.Roots.chart_active chart complete.independent
  refine ⟨?_,?_,canonicalName_inj _ _,?_,?_⟩
  · rintro (⟨i,b⟩|x)
    · exact (Tree.slot_lt (i.val,b)).trans_le (Nat.le_add_right _ _)
    exact Nat.add_lt_add_left x.val.isLt (2*m)
  · rintro (⟨i,b⟩|x)
    · exact (h.ordinary _).mpr (Instance.mem_positions.mpr i.property)
    exact (h.active _).mpr ((active x).mp x.property)
  · intro j hj on
    rcases edge_cases hj with ⟨⟨i,b⟩,rfl⟩|⟨v,rfl⟩
    · have mem := Instance.mem_positions.mp ((h.ordinary _).mp on)
      exact ⟨.inl (⟨i,mem⟩,b),rfl⟩
    exact ⟨.inr ⟨v,(active v).mpr ((h.active v).mp on)⟩,rfl⟩
  intro x
  rw [complete.basis_apply]
  rcases x with ⟨i,b⟩|x
  · exact (column_input G (i.val,b)).symm
  exact (column_completion G x.val).symm

end GMP.Tour
