import NR53.DelayedRanked

/-! An earliest contact in the normalized order is either an insertion or an actual hit by the same unmodified slot in the posted list. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x : I → F}
namespace Delayed
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}

variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}

variable {P : I → Prop} {N : Table F H I} {G : Posted F I} {τ : I → ℕ}
  {B : Set I}

open Guide
def Strikes (g : Guide E) (i j : I) := g.active j ∧ (D.B *ᵥ g.vec j) i ≠ 0
def Extra (g : Guide E) (L : Posted F I) (i j : I) :=
  j ∈ g.needed L ∧ (D.B *ᵥ g.vec j) i ≠ 0
def Raw (D : Family F I U) (L : Posted F I) (i j : I) :=
  L.used j ∧ (D.B *ᵥ L.v j) i ≠ 0

namespace Closed
variable [Fintype H] (s : Closed E M L σ)
include s
open Guide EndTime
variable (g : Guide E) {id : I → ℕ}
include g

theorem by_auxiliary (u : ∀ i, id i < n) (h : Strikes g i j)
    (e : j ∉ g.needed L) (d : ¬Raw D L i j) :
    ∃ l, Extra g L i l ∧ g.layout L σ n id l < g.layout L σ n id j := by
  have a := (g.normalized_all s.sealed h.1).resolve_right e
  have z : (D.B *ᵥ L.v j) i = 0 := by_contra fun r => d ⟨a,r⟩
  obtain ⟨l,c,t,q⟩ := s.sparse _ a
  have v := g.normalize_pair (i:=j) (j:=l) (b:=c) (by rw [← q];exact s.space j a)
  have m : L.v j = g.normalized j - c • g.normalized l := q.trans v
  rw [m,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero] at z
  have r : c * (D.B *ᵥ g.normalized l) i ≠ 0 := by
    rw [← z,normalized,ite_eq_left h.1];exact h.2
  obtain ⟨c₀,r⟩ := mul_ne_zero_iff.mp r
  have f : g.active l := by
    by_contra y
    exact r (by rw [normalized,ite_eq_right y,mulVec_zero];rfl)
  have w := aux_appears q t c₀
  have b : l ∈ g.needed L := ⟨f,j,a,t,w⟩
  refine ⟨l,⟨b,by simpa only [normalized,ite_eq_left f] using r⟩,?_⟩
  rw [layout,revised,revised,ite_eq_left b,ite_eq_right e,ite_eq_left a]
  exact g.added_lt u a (g.same_point s.sealed.toLedger a w) (.inr w)

end Closed
end Delayed
end NR53.Skew.Hubs
