import NR15.Tier.StudySignal
/-! The final physical source is determined by the fold producing
the ordinary tree. Uncompressed and packetized histories agree on
all coefficients that participate in the fold. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Matrix Finset Classical
open NR53.Branched NR53.Branched.Terminal NR15.Digit NR53.Phase
open NR15.Trace NR53.Phys.Bands NR53.Phys.Bands.Level NR53.Wedge
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
namespace Witness
variable (b : Witness t x) (a : Mem F)
abbrev external := fetch b.n (tested (seed (t:=t) (x:=x) a))

theorem recovery_spec :
    Available (seed (t:=t) (x:=x) a) ∧
      ∃ u, Settlement b.A b.label b.s b.price (piles b.n (board (depot x))) (home b.R) b.D.B u ∧
        ∀ i, b.external a ⬝ᵥ u i = b.src a i := by
  obtain ⟨⟨E,V,_,_,_,T,D,g,M,c,_⟩,_⟩ :=
    Wire.Reader.frame b.q b.c b.sync.pair b.cert.openFrame.ordered b.cert.sums
  obtain ⟨u,m⟩ := b.priced
  have y : Wire.Reader.Source (Wire.Reader.cabinet (depot x)) b.label b.A u :=
    ⟨Wire.Reader.transfer (x:=board (depot x)) (n:=b.n) b.q.filed.length m.model,m.alt,m.legal,m.tones⟩
  have h := matched b.τ
  have d := partner_eq b.env.names
  let v := (seed (t:=t) (x:=x) a).2.2
  obtain ⟨_,_,_,w⟩ := replayed c y h d v
  refine ⟨available c y h d (b.cert.full.reader_ready b.cert.sums) v,u,?_,w⟩
  have p := m.model
  obtain ⟨pin,me⟩ := Phys.printed (z:=board (depot x)) b.c.stack.root.data
  change Settlement _ _ (Front.paint b.n (board (depot x)).1.1) _ _ _ _ _ at p
  rw [b.q.filed.trace.paint,pin,me] at p
  exact p

end Witness
end NR15.Tier.Study
