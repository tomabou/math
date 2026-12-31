import Rank2.Prime.ExponentBudget
import Rank2.Prime.ExponentAppend
import Rank2.Prime.ExponentIdentity

/-! Combining a named deletion-minimal support and a second call to recovery yields
an actual nonzero exponent vector for that same named minor. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Exponent
open Polynomial

variable {ε : ℝ}

def Speed (ε : ℝ) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ),
    ∃ (k : ℕ) (_ : 0 < k) (q : Program n p m k) (w : ℕ),
      Works q w P ∧ (w:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(7/2+ε))

theorem combine_speed (he : 0 < ε) (hp : Primal.Speed ε) (ht : Target ε) :
    Speed ε := by
  obtain ⟨D,P,hD,hp⟩ := hp
  obtain ⟨A,Q,hA,ht⟩ := ht
  obtain ⟨R,hR⟩ := vector Q
  have h : 0 < scale ε := by unfold scale; positivity
  refine ⟨D+(A*scale ε+105),P+R,by positivity,fun n p m => ?_⟩
  obtain ⟨k,hk,u,w,hu,hw⟩ := hp n p m
  obtain ⟨q,v,hq,hv⟩ := ht (side n m) (side p m) m true
  obtain ⟨f,hf⟩ := hR hq
  refine ⟨k,hk,_,_,append_works hu hf,?_⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add hw (budget he hA hv)

end Rank2.Exponent

