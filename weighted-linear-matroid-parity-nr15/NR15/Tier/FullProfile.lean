import NR15.Tier.Scalar
import NR15.Tier.Perturb
/-! Lift pricing from the actual flip sets to the auxiliary
ordinary pair labels, breaking new ties only. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Matrix Ordinary Sum NR53.Skew Finset Submodule
open scoped Classical
variable {F W : Type} [Field F] [Fintype W] [DecidableEq W]
  {x : Input F} {K : Matrix (B x) W F} {f : B x ⊕ W → F}
  {leg : Y x → B x ⊕ W} {key : Ticket x → ℤ}

theorem picks_modular (h : Exterior.Price key) : Exterior.Modular (key ∘ picks) := by
  intro i U V u v
  rcases pair_cases x i with ⟨i,rfl⟩|⟨i,rfl⟩
  · have a (T : Labels x) : picks (insert (initialPair x i) T) = picks T := by
      ext j
      simp [(distinct_pairs x i j).symm]
    simp only [Function.comp_apply,a,add_comm]
  · have a (T : Labels x) : picks (insert (candidatePair x i) T) = insert i (picks T) := by
      ext j
      simp [(candidate_inj x).eq_iff]
    simp only [Function.comp_apply,a]
    exact h.add _ _ _ (mt (mem_picks _ _).mp u) (mt (mem_picks _ _).mp v)

theorem ticket_good (inj : Function.Injective leg) (V : Ticket x) :
    Legal (ticket leg V) leg :=
  legal_ticket fun _ _ _ _ _ _ e => Prod.mk.inj (inj e)

theorem ticket_ratio (mono : MonoTrial (white x) f) (inj : Function.Injective leg)
    {V : Ticket x} {z : Option (Y x) → F} (v : Response F (originalCheck K f leg V) z) :
    ∃ c : F, c ≠ 0 ∧ whole F leg (family K f leg (ticket leg V)) = c • z :=
  whole_ratio _ (ticket_good inj _) mono inj (by rw [picks_ticket];exact v)

theorem ticket_greedy (mono : MonoTrial (white x) f) (inj : Function.Injective leg)
    {T : Ticket x → Option (Y x) → F} (v : ∀ V, Response F (originalCheck K f leg V) (T V))
    (h : Exterior.Price key) :
    ∃ price, Exterior.Price price ∧ ∀ V ∈ greedy F T key,
      ticket leg V ∈ greedy F (family K f leg) price := by
  obtain ⟨price,a,b⟩ := Exterior.strict_refinement (picks_modular h)
  refine ⟨price,a,?_⟩
  intro V hv
  apply greedy_map_subset (whole F leg)
  intro m
  let A := before F T key V
  have s : before F (whole F leg ∘ family K f leg) price (ticket leg V) ≤ A := by
    apply before_le
    intro U q
    by_cases g : Legal U leg
    · have e := b U (ticket leg V) q
      simp only [Function.comp_apply,picks_ticket] at e
      have z : key (picks U) < key V :=
        lt_of_le_of_ne e fun t => q.ne (by rw [← h.strict t,ticket_legal g])
      obtain ⟨c,_,l⟩ := whole_ratio U g mono inj (v (picks U))
      rw [Function.comp_apply,l]
      exact smul_mem _ _ (mem_before F _ z)
    rw [Function.comp_apply,whole_zero U g]
    exact zero_mem _
  obtain ⟨c,n,l⟩ := ticket_ratio mono inj (v V)
  have e := s m
  rw [Function.comp_apply,l] at e
  exact hv (by simpa [smul_smul,n] using smul_mem A c⁻¹ e)

end NR15.Tier.Builder
