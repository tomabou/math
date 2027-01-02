import NR15.Port.Issue
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart

theorem issue_color {x : Digit.Frame F} (v : NR15.Port.Polished t x) :
    Monochrome (NR15.Port.issue t x) := by
  obtain ⟨⟨_,e,_,_,_,_,_,g⟩,_,h,_⟩ := v.extracted
  let n := Digit.width x
  let d := Digit.height x
  let y := (NR15.Port.press x).1
  let Y := NR15.Port.labelsFor t x
  have q : Bands.rowSet n y.1.2.1 = univ.filter (fun i : Fin n => i.val < d) := by
    refine Finset.eq_of_subset_of_card_le (fun i h => mem_filter.mpr ⟨mem_univ _,
      g.low i (mem_filter.mp h).2⟩) ?_
    rw [show (Bands.rowSet n y.1.2.1).card = d from h]
    exact Finset.card_le_card_of_injOn Fin.val
      (fun i v => mem_range.mpr (mem_filter.mp v).2) Fin.val_injective.injOn |>.trans (card_range _).le
  refine ⟨d,?_⟩
  change ∀ i : Fin n, NR15.Port.spots Y i.val = true →
    NR15.Port.cleanBits n Y.tags.2.2.2 y.1.2.1 i.val = decide (i.val < d)
  intro i hi
  have r : i ∈ realm e := (g.identified.real i).mp hi
  rw [g.identified.paint,NR15.Port.color_eq (real_active _ r)]
  apply Bool.eq_iff_iff.mpr
  have z := Finset.ext_iff.mp q i
  simpa [Bands.rowSet,Bands.colors] using z

theorem start_color {x : Digit.Frame F} (v : Station.Trimmed t x (span t)) :
    Monochrome (NR15.Port.start t x) := issue_color (NR15.Port.polish v)


end NR15.Port
