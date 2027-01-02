import NR15.Tier.OddCapacity
import NR15.Tier.StudyFiltered
/-! At most linearly many selected labels per test. Each label is
bounded by the rank, even before the auxiliary coordinates are removed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew Finset Classical Matrix
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge
open NR15.Trace SignedTerminal Chart
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {p r : ℕ}

theorem many {A : Chart.Form F p} {d : Axis p → F} {J V : Selection p}
    (c : 2*J.card = r) (a : SameSide J A)
    {v : Option (Axis p) → F}
    (y : Response F (padded (border A d) (region V)) v) (z : v ≠ 0) :
    V.card ≤ 2*r+2 := by
  let f : Option (↥(V ∩ J : Selection _) × Bool) → Option (Axis p) :=
    Option.map (Ledger.leg _)
  let g : ↥(V \ J : Selection _) × Bool → Option (Axis p) := some ∘ Ledger.leg _
  have h := padded_count (y.line z) f g ((Option.some_injective _).comp (Ledger.leg_inj _))
    (fun k => Set.mem_insert_of_mem _ ⟨_,(mem_sdiff.mp k.1.property).1,rfl⟩)
    (by
      intro i hi hn k
      rcases hi with rfl|⟨i,hi,rfl⟩
      · exact (hn ⟨none,rfl⟩).elim
      have ni : i.1 ∉ J := fun t =>
        hn ⟨some (⟨i.1,mem_inter.mpr ⟨hi,t⟩⟩,i.2),rfl⟩
      exact a i (Ledger.leg _ k)
        (iff_of_false ni (mem_sdiff.mp k.1.property).2))
  simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at h
  have b := card_sdiff_add_card_inter V J
  have v := card_le_card (inter_subset_right (s₁:=V) (s₂:=J))
  omega

theorem short_label {t : SignedTerminal.Test F} {K : t.options} {v : t.vectors}
    (h : Response F (t.check K) v) (n : v ≠ 0) : K.card ≤ 2*t.x.rows+2 :=
  many t.valid.basis.2 t.same h n

end NR15.Tier.Study
