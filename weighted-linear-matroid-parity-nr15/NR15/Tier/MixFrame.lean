import NR15.Tier.MixCalendar
import NR15.Tier.NarrowExpose
import NR15.Flag.MixedTrim
/-! A common top history for the numerical large-star table and
the small-star terminal calls. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root

namespace Desk
variable (d : Desk F) {Q : d.H → Tagged F (Fin d.n) (Fin d.t.pairs)}
  (r : Registered d.q d.c Q)
include r

theorem registration :
    ∃ raw, Deployed d.q d.c raw ∧ Canonical Q d.P d.O raw ∧
      Origin.Captured d.R d.f (evalAt d.n (warehouse d.x).1.1.2)
        (pairFee (d.t.read d.x).chosen (markedCost d.t.charge (d.t.read d.x).marks))
        d.O raw d.τ d.computed.alt d.W := by
  obtain ⟨raw,u,v⟩ := deploy_calendar d.q d.c d.opened.unique r
  have y : Origin.Physical d.q.base.alt d.τ Sum.inl d.R (others d.R d.f) d.u Q :=
    Origin.calendar_physical d.q.base.alt r (Origin.physical_view d.q d.c d.source)
  refine ⟨raw,u,v,?_⟩
  intro i K t
  obtain ⟨l,o,x,e⟩ := y.observed (d.q.raw d.c) v (Calendar.labels r).1.account i K t
  have eq : Origin.pushWord d.computed.alt d.W l = Origin.pushWord d.q.base.alt d.u l :=
    d.computed.evaluation d.q.base.alt l (Origin.saturated o)
  exact ⟨l,o,by rw [eq]; exact x,by rw [eq]; exact e⟩

def matching (r : Registered d.q d.c Q) : Desk F :=
  {d with raw := (d.registration r).choose
          deployed := (d.registration r).choose_spec.1
          captured := (d.registration r).choose_spec.2.2}

theorem named : Canonical Q d.P d.O (d.matching r).raw :=
  (d.registration r).choose_spec.2.1
end Desk

structure Hybrid (F : Type) [Field F] [DecidableEq F] where
  a : Narrow F
  Q : a.d.H → Tagged F (Fin a.n) (Fin a.d.t.pairs)
  reg : Registered a.d.q a.d.c Q
  cal : Canonical Q a.d.P a.d.O a.d.raw
  old : a.J → NR15.Flag.Ordered.Ledger F a.n (Fin a.d.t.pairs)
  valid : Row.Valid old Q (warehouse a.d.x)
  θ : ∀ i, Fin (old i).n → Fin a.n
  raw : Fin a.n → Fin a.n → F
  w : Mixed.Display F
  shown : Mixed.Stored old (fun i => ¬a.Small i) (warehouse a.d.x) θ raw w

end NR15.Tier.Market

