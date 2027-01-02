import NR53.ChartModel

/-! Original label to physical pair position, with a public
interchange of the target and the last ordinal. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reprice
open Finset Matrix Skew Skew.Hubs Wedge Front Ordinary
variable {F : Type} [Field F] [DecidableEq F] {x : Input F} {v : Mem Bool} {a : Roster}

section

def location (v : Mem Bool) (a : Roster) (l : MapBack) (j : ℕ) :=
  if v j then l.1 j else a.1.1+a.2.1.1+l.2.2 j

omit [Field F] [DecidableEq F] in
theorem locate (o : FullOrder (x.decode v) x.rows a) (i : Fin x.pairs) :
    location v a (backIds a) i.val = o.number (.inl i) := by
  by_cases h : i ∈ x.decode v
  · have u : v i.val = true := (mem_filter.mp h).2
    rw [location,ite_eq_left u,Order.number,dite_eq_left h]
    exact invIds_at o.pairs o.atPair ⟨i,h⟩
  · have u : v i.val ≠ true := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
    rw [location,ite_eq_right u,Order.number,dite_eq_right h]
    exact congrArg _ (invIds_at o.free o.atFree ⟨i,mem_compl.mpr h⟩)

end

end NR53.Reprice
