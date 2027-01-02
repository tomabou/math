import NR15.Tier.StudyUniversal
/-! A common final chart in which each original test has a
price-attaining transported test, whenever the test sees a coefficient. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Skew.Hubs
open NR53.Wedge.Recover NR15.Root.Tags NR15.Tier.Origin
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}

namespace Witness
variable (b : Witness t x) (a : Mem F)

abbrev End := Arrival b.A b.label (arrival t x a)
abbrev grid := Fin b.n
abbrev cell (d : b.End a) := d.H → Tagged F (Fin b.n) (Fin t.pairs)
abbrev lookup (d : b.End a) (Q : b.cell a d) :=
  Exact b.A b.τ (tag t) (due t x) d.R (piles b.n (arrival t x a)) d.P Set.univ Q

structure Endpoint where
  d : b.End a
  Q : b.cell a d
  known : b.lookup a d Q
  unique : Determined Q Set.univ
  physical : Physical b.q.base.alt b.τ (tag t) d.R Set.univ d.u Q
  source : read d.u d.D.c = b.src a
  rows : ∀ c, c ≠ 0 → ∃ z r, read d.u z = c ∧ quote (arrival t x a).1.1 z r ∧
    ∀ v, fees d.R d.P z v → BestPrice (fees d.R d.P z) r

theorem arrived (m : b.One a) : Nonempty (Endpoint b a) := by
  obtain ⟨_,u,l,q⟩ := b.recovery_spec a
  obtain ⟨d,e,y⟩ := transported (b.walk a m) (u:=u) l.view
  have g := b.raw d.stack (b.history a m)
  obtain ⟨Q,p,k,r⟩ := Origin.physical g b.q.base.alt d.view
  refine ⟨⟨d,Q,p,k,r,e.trans (funext q),?_⟩⟩
  intro c n
  obtain ⟨w,rfl⟩ := readable (Wire.onto l) c
  have nw : w ≠ 0 := by
    rintro rfl
    exact n (by ext; simp [Study.read])
  obtain ⟨v,t⟩ := bid_exists (evalAt b.n (clock _ _ a).1.1.1.2) (clock _ _ a).1.1.2.1 nw
  obtain ⟨z,j,f,h,i,o⟩ := y w v t
  rw [← i] at o
  refine ⟨z,j,f,h,fun w e => ⟨?_,o.lower⟩⟩
  rcases o.or_best with l|l
  · have hfee := e
    obtain ⟨_,_,_,q,_⟩ := hfee
    rw [← p.forgetful] at q
    obtain ⟨J,u⟩ := rejoin q
    have j₁ := (u.priced p.account.price p.account.dis).2
    have j₂ := b.horizon a t J
    have j₃ := o.lower w e
    rwa [show j = w by omega]
  exact l

end Witness
end NR15.Tier.Study
