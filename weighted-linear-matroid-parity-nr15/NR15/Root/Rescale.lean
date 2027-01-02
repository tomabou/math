import NR15.Root.Port

/-! Label extraction and strict priority are invariant under
independent nonzero field scalings of all realized columns. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slots
open NR53 Finset Submodule
variable {F J I M : Type} [Field F] [AddCommGroup M] [Module F M]
  [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] {Y : J → Type}
  {u v : ∀ i, Y i → M} {rank : ∀ i, Y i → ℕ} {i : J}
  {owner : I → J} {L : ∀ i, Y i → Finset I} {raw : J → Finset I → M}

theorem Dictionary.rescale (h : Dictionary F owner raw u L rank)
    (g : ∀ i y, ∃ t : F, t ≠ 0 ∧ v i y = t • u i y) : Dictionary F owner raw v L rank := by
  have inc (i : J) (T : Set (Y i)) : span F (u i '' T) ≤ span F (v i '' T) := by
    refine span_le.mpr ?_
    rintro _ ⟨y,p,rfl⟩
    obtain ⟨t,n,e⟩ := g i y
    have w : v i y ∈ span F (v i '' T) := subset_span ⟨_,p,rfl⟩
    simpa [e,inv_smul_smul₀ n] using (span F (v i '' T)).smul_mem t⁻¹ w
  refine ⟨h.region,?_,fun i y D b s => inc _ _ (h.strict _ _ D b s)⟩
  intro i y
  obtain ⟨c,n,a⟩ := h.leading i y
  obtain ⟨d,m,g⟩ := g i y
  exact ⟨c/d,div_ne_zero n m,by rw [g,smul_smul,div_mul_cancel₀ _ m]; exact inc _ _ a⟩

end NR15.Root.Slots

namespace NR15.Root.Tags
open NR53 NR53.Skew NR53.Branched NR53.Wedge
variable {F H U : Type} [Field F] [DecidableEq F] {n p : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {f : Fin n → Prop}
  [Fintype U] [DecidableEq H] [Fintype (Pillar R f)]
  {Y : Pillar R f → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {o : ∀ i,Y i} {rank : ∀ i,Y i → ℕ}
  {label : ∀ i, Y i → Selection p} {v u : ∀ i, Y i → Fin n → F}
  {owner : Fin p → Pillar R f} {raw : Pillar R f → Selection p → Channel F (Fin n)}

theorem Candidates.rescale (h : Candidates owner raw o u label rank)
    (g : ∀ i y, o i ≠ y → ∃ t : F, t ≠ 0 ∧ v i y = t • u i y) :
    Candidates owner raw o v label rank := by
  refine ⟨h.dictionary.rescale ?_,h.first,h.real⟩
  intro i y
  by_cases e : o i = y
  · exact ⟨1,one_ne_zero,by simp [letters,e]⟩
  obtain ⟨t,m,b⟩ := g i y e
  exact ⟨t,m,by simp only [letters,ite_eq_right e,b,map_smul,mul_smul_comm]⟩

theorem Pure.rescaled {price paint : Fin n → ℤ} {fee : Fin p → ℤ}
    (a : Pure R f price paint fee owner raw)
    (b : ∀ i, Tier.Tiers F (raw i) Finset.card (label i))
    (g : ∀ i y, label i y ≠ ∅ → ∃ t : F, t ≠ 0 ∧ v i y = t • exactArms raw label i y) :
    ∃ o, Candidates owner raw o v label (levels label) := by
  obtain ⟨o,h⟩ := a.tiers b
  exact ⟨o,h.rescale fun i y e => g i y (fun d => e (h.real _ _ d).symm)⟩

end NR15.Root.Tags
