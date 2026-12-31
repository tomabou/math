import Rank2.Forest.BalancedVault

/-! Recording the actual root order preserves additive budgets exactly. -/
set_option autoImplicit false
namespace Rank2.Forest
section
variable {I : Type} [Fintype I]
noncomputable section
/-- Order by the specified physical key whenever the key is faithful.
The fallback makes the logic total even for inadmissible tables. -/
def serial (key : I → ℕ) : List I := by
  classical
  exact if h : ∃ e : Fin (Fintype.card I) ≃ I, StrictMono (key ∘ e) then
    List.ofFn (h.choose : Fin _ → I)
  else Finset.univ.toList

@[simp] theorem serial_length (key : I → ℕ) :
    (serial key).length = Fintype.card I := by
  unfold serial
  split <;> simp

@[simp] theorem belongs (key : I → ℕ) (i : I) : i ∈ serial key := by
  unfold serial
  split
  · next h => exact List.mem_ofFn.mpr (h.choose.surjective i)
  · simp

end
end

theorem sum_serial {I : Type} [Fintype I] (key : I → ℕ) (f : I → ℕ) :
    ((serial key).map f).sum = ∑ i, f i := by
  classical
  unfold serial
  split
  · next h =>
      rw [List.map_ofFn,List.sum_ofFn]
      exact Equiv.sum_comp h.choose f
  · exact Finset.sum_map_toList _ _
end Rank2.Forest

