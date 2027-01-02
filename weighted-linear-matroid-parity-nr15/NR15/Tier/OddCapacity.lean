import NR15.Tier.Positive
/-! A nonzero bordered response has a one-dimensional kernel.
The number of unselected pairs it uses exceeds the number of
selected pairs by at most one. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier
open Matrix Module Finset

theorem padded_count {F I R K : Type} [Field F] [Fintype I] [Fintype K] [Fintype R]
    [DecidableEq I] {A : Matrix I I F} {S : Set I} {v : I → F}
    (l : Line F (padded A S) v)
    (r : R → I) (g : K → I) (h : Function.Injective g) (sub : ∀ i, g i ∈ S)
    (s : ∀ i ∈ S, i ∉ Set.range r → ∀ k, A i (g k) = 0) :
    Fintype.card K ≤ Fintype.card R + 1 := by
  obtain ⟨i,e⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp l.ne
  let L := gather F g
  let B := ((lookup F r).comp A.mulVecLin).prod (LinearMap.proj i)
  have inj : Function.Injective (B.comp L) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have a : (A *ᵥ L y) ∘ r = 0 := congrArg Prod.fst hy
    have b : L y i = 0 := congrArg Prod.snd hy
    have u : padded A S (L y) := by
      refine ⟨fun j t => gather_miss (by rintro ⟨k,rfl⟩;exact t (sub k)) y,?_⟩
      intro j hj
      by_cases w : j ∈ Set.range r
      · obtain ⟨k,rfl⟩ := w
        exact congrFun a k
      change A j ⬝ᵥ gather F g y = _
      rw [dot_gather,show A j ∘ g = 0 from funext (s j hj w),zero_dotProduct]
    obtain ⟨t,ht⟩ := l.gen _ u
    rw [ht,Pi.smul_apply,smul_eq_mul] at b
    rw [(mul_eq_zero.mp b).resolve_right e,zero_smul] at ht
    exact funext fun k => (gather_tag h y k).symm.trans (congrFun ht _)
  simpa only [finrank_pi,finrank_prod,finrank_self] using
    LinearMap.finrank_le_finrank_of_injective inj

namespace Deal
open NR53 NR53.Skew
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F} {Z : Chart.Form F (pairs x)}
  {d : Axis x → F} {v : Option (Axis x) → F} {V : Selection (pairs x)}

theorem odd_count (p : Positive x Z) (y : Response F (check x Z d V) v) (z : v ≠ 0) :
    V.card ≤ 2*(rows x+1) ∧ (selected x ∆ V).card ≤ rows x+2 := by
  let J := selected x
  let r : Option (↥(V ∩ J : Selection _) × Bool) → Option (Axis x) :=
    Option.map (Ledger.leg _)
  let g : ↥(V \ J : Selection _) × Bool → Option (Axis x) := some ∘ Ledger.leg _
  have l := y.line z
  have h := padded_count l r g ((Option.some_injective _).comp (Ledger.leg_inj _))
    (fun k => Set.mem_insert_of_mem _ ⟨_,(mem_sdiff.mp k.1.property).1,rfl⟩)
    (by
      intro i hi hn k
      rcases hi with rfl|⟨i,hi,rfl⟩
      · exact (hn ⟨none,rfl⟩).elim
      have ni : i.1 ∉ J := fun t =>
        hn ⟨some (⟨i.1,mem_inter.mpr ⟨hi,t⟩⟩,i.2),rfl⟩
      exact p.standard.choose_spec.same i (Ledger.leg _ k)
        (iff_of_false ni (mem_sdiff.mp k.1.property).2))
  simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at h
  have a := card_sdiff_add_card_inter V J
  have b := card_le_card (inter_subset_right (s₁:=V) (s₂:=J))
  have j : rows x = 2*J.card := by rw [show J = selected x by rfl,selected_count]
  have u : (J ∆ V).card ≤ (J \ V).card + (V \ J).card := card_union_le _ _
  have w := card_sdiff_add_card_inter J V
  rw [inter_comm] at w
  change _ ∧ (J ∆ V).card ≤ _
  omega
end Deal
end NR15.Tier
