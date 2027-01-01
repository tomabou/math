import FastLDMI.Core.Pfaffian
import FastLDMI.Core.Paths
import FastLDMI.Core.Mask

open Finset LDMI
open scoped symmDiff

namespace FastLDMI.Pf

noncomputable section
open scoped Classical

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A : Mat V K} {s t : Finset V} {p : V → V}

/-- If there are more than two singleton vertices, some nonempty
collection of proper, pair-preserving cuts can be imposed. -/
theorem split_mask (a : Alt A) (hr : Reg A s)
    (hp : Paired p (s \ t)) (many : 2 < (s ∩ t).card) :
    ∃ q : Cuts V, Reg (masked A q) s ∧ q.Nonempty ∧
      ∀ c ∈ q, c ⊂ s ∧ c.Nonempty ∧ Paired p (c \ t) := by
  let U := s.powerset.filter fun c => c ⊂ s ∧ c.Nonempty ∧ Paired p (c \ t)
  suffices h : ∃ q ∈ U.powerset, q.Nonempty ∧ Reg (masked A q) s by
    obtain ⟨q,hq,ne,reg⟩ := h
    exact ⟨q,reg,ne,fun c hc => (mem_filter.mp (mem_powerset.mp hq hc)).2⟩
  by_contra no
  have he : ∑ q ∈ U.powerset, coeff K q * pf (masked A q) s ≠ 0 := by
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simpa [coeff] using (regular_iff a s).mp hr
    intro q hq hne
    have z : ¬ Reg (masked A q) s :=
      fun hz => no ⟨q,hq,nonempty_iff_ne_empty.mpr hne,hz⟩
    rw [regular_iff (mask_alt a q), not_not] at z
    rw [z,mul_zero]
  obtain ⟨m,hm,hne⟩ := witness a U.powerset (coeff K) he
  obtain ⟨x,hx⟩ := card_pos.mp (lt_trans (by decide : 0 < 2) many)
  have e : s \ (s ∩ t) = s \ t := by ext; grind
  obtain ⟨c,cs,cx,cp,cm,hk⟩ :=
    path_vertices inter_subset_left (show Paired p (s \ (s ∩ t)) by rwa [e]) hm hx
  have ec : c ∩ (s ∩ t) = c ∩ t := by ext; grind
  rw [ec] at hk
  have ed : c \ (s ∩ t) = c \ t := by ext; grind
  rw [ed] at cp
  have strict : c ⊂ s := by
    refine ⟨cs,fun sub => ?_⟩
    rw [Subset.antisymm sub cs] at many
    omega
  have hc : c ∈ U := mem_filter.mpr ⟨mem_powerset.mpr cs,strict,⟨x,cx⟩,cp⟩
  apply hne (zero_matching U hc _)
  exact fun i hi => ⟨fun h => cm.mem h, fun h => hm.inv hi ▸ cm.mem h⟩

end
end FastLDMI.Pf
