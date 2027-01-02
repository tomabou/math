import NR15.Tier.StudyPack

/-! Projection of the graph through one actual completed digit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Matrix Finset Classical
open NR53.Branched NR53.Branched.Terminal NR15.Digit NR53.Phase
open NR15.Trace NR53.Phys.Bands NR53.Phys.Bands.Level
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}

abbrev after (t : Stage F) (x : Digit.Frame F) := t.x.decode x.1.1.1

namespace Witness
variable (b : Witness t x)

include b in
theorem decoded : CompletePairs t.x.matrix (after t x) ∧
    take t x = withExtra (after t x) (extra t.a) := by
  let h := extra t.a
  have f : Extra.front t.x.pairs h (take t x) = after t x := by
    ext i
    refine (Extra.front_iff (p:=t.x.pairs) (h:=h) (take t x) i).trans ?_
    refine (mem_filter.trans (and_iff_right (mem_univ _))).trans ?_
    symm
    exact mem_filter.trans (and_iff_right (mem_univ _))
  have r := Extra.recover (p:=t.x.pairs) (h:=h) (take t x)
  rw [f] at r
  have e := (t.stamp.extension (after t x) (Extra.back t.x.pairs h (take t x))).mp
    (r.symm ▸ b.old.basis)
  rw [e.2] at r
  exact ⟨e.1,r.symm⟩

theorem booked :
    ∃ U : Chart.Change F t.pairs, Chart.Shows x.2.2 U ∧
      Chart.Represents (Chart.rewriteMat t.array.matrix U)
        (withExtra (after t x) (extra t.a)) b.B := by
  rw [← b.decoded.2]
  exact b.represented

abbrev visible := b.B.submatrix (Chart.up (p:=t.x.pairs) (extra t.a)) (Chart.up (extra t.a))

theorem gate {C : Chart.Form F t.x.pairs} (q : Chart.Quotient (physical t.x t.a) (after t x) C)
    (s : SameSide (after t x) C) (a : Alt C) :
    ∃ (U : Chart.Change F t.x.pairs) (v : Chart.Shows x.2.2 U),
      SameGraph C b.visible (change v (after t x)) := by
  obtain ⟨U,v,l⟩ := b.booked
  have u : SameSide (withExtra (after t x) (extra t.a)) b.B := by rw [← b.decoded.2];exact b.same
  exact ⟨_,shown v,connect ((t.stamp.extension _ _).mpr ⟨b.decoded.1,rfl⟩) q s a l u b.alt v⟩

namespace Report
variable {b} (d : b.Report)
abbrev full := changed b.A d.U
abbrev keep (b : Witness t x) := b.legs ∘ Chart.up (p:=t.x.pairs) (extra t.a)
abbrev C := (d.full.submatrix b.legs b.legs).submatrix
  (Chart.up (p:=t.x.pairs) (extra t.a)) (Chart.up (extra t.a))
abbrev shift : Chart.Change F t.x.pairs :=
  (closed t.x.pairs (extra t.a)).axes ((grouped b.τ).axes d.U)

theorem graph : SameGraph b.visible d.C d.shift :=
  ((NR15.Trace.same d.U b.A).restrict (grouped b.τ)).restrict (closed t.x.pairs (extra t.a))

theorem column (y : Fin b.n → F) : d.shift.cov (y ∘ keep b) = d.U.cov y ∘ keep b := by
  exact ((closed t.x.pairs (extra t.a)).cov ((grouped b.τ).axes d.U) (y ∘ b.legs)).trans (congrArg (fun z => z ∘ Chart.up (p:=t.x.pairs) (extra t.a)) ((grouped b.τ).cov d.U y))

set_option maxHeartbeats 1200000 in
theorem packed : Chart.Quotient (physical t.x (pack t x)) (after t x) d.C := by
  have m := d.interior
  rw [b.decoded.2] at m
  have g := Carries.graph d.model.carries b.price
  have y := transfer (P:=t.x) (y:=x.1.1.1) (v:=addr x)
    (a₀:=b.legs) b.decoded.1 t.stamp.extension (fun i j => by
      cases j
      · exact b.env.names.tip i
      exact b.env.names.other i) d.exact g m
  exact Chart.Quotient.pack (t:=table t x) y.2 y.1 t.pos

end Report
end Witness
end NR15.Tier.Study
