import NR15.Tier.RealTerm
import NR15.Tier.Ticket
import NR15.Tier.SignedTerminal
/-! Reading the whole response, trial coordinate included, from
the sparse ordinary family. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Matrix Ordinary Sum NR53.Skew SignedTerminal
open scoped Classical
variable {F W : Type} [Field F] [Fintype W] [DecidableEq W]
  {x : Input F} {K : Matrix (B x) W F} {f : B x ⊕ W → F}
  {leg : Y x → B x ⊕ W}

def whole (F : Type) [Field F] {x : Input F} (leg : Y x → B x ⊕ W) :=
  (lookup F (Option.map leg)).comp (uncopy F (white x) leg)

theorem whole_zero (T : Labels x) (b : ¬Legal T leg) :
    whole F leg (family K f leg T) = 0 := by
  rw [whole,LinearMap.comp_apply,family,uncopy_diagram,invalid b (lineVec_response T),map_zero]

theorem region_picks (T : Labels x) :
    region (picks T) = Set.range (Option.map (indexLeg T)) := by
  ext i
  cases i with
  | none => exact iff_of_true (Set.mem_insert _ _) ⟨none,rfl⟩
  | some i =>
    rw [region,Set.mem_insert_iff,or_iff_right (Option.some_ne_none _)]
    constructor
    · rintro ⟨j,t,u⟩
      exact ⟨some (⟨j.1,(mem_picks T j.1).mp t⟩,j.2),u⟩
    · rintro ⟨_|j,u⟩
      · contradiction
      exact ⟨indexLeg T j,(mem_picks _ _).mpr j.1.property,u⟩

def originalCheck (K : Matrix (B x) W F) (f : B x ⊕ W → F) (leg : Y x → B x ⊕ W)
    (V : Ticket x) := padded (border ((bipartite K).submatrix leg leg) (f ∘ leg)) (region V)

theorem whole_ratio (T : Labels x) (good : Legal T leg) (mono : MonoTrial (white x) f)
    (inj : Function.Injective leg) {z : Option (Y x) → F}
    (u : Response F (originalCheck K f leg (picks T)) z) :
    ∃ c : F, c ≠ 0 ∧ whole F leg (family K f leg T) = c • z := by
  have h := principal_kernel (border ((bipartite K).submatrix leg leg) (f ∘ leg))
    (Option.map_injective (indexLeg_inj T))
  rw [border_sub,← region_picks] at h
  obtain ⟨v,r⟩ := exists_response (F := F) (nullspace
    (border ((bipartite K).submatrix (leg ∘ indexLeg T) (leg ∘ indexLeg T))
      (f ∘ leg ∘ indexLeg T)))
  obtain ⟨c,a,b⟩ := reduction id good mono (lineVec_response T) r
  obtain ⟨d,e,l⟩ := (h.transport r).ratio u
  have J (z : Option (Y x) → F) :
      lookup F (Option.map leg) (gather F (Option.map leg) z) = z :=
    funext (gather_tag (Option.map_injective inj) z)
  refine ⟨c*d,mul_ne_zero a e,?_⟩
  rw [whole,LinearMap.comp_apply,family,uncopy_diagram,b,map_smul,← smul_smul,← l]
  congr 1
  rw [← J (gather F (Option.map (indexLeg T)) v),gather_comp]
  simp [Option.map_comp_map]

end NR15.Tier.Builder
