import NR15.Root.HighPrice
import NR15.Flag.Seed
import NR15.Root.HighGale

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ} {J : Issuer F}
    {t : Digit.Stage F} {x : Digit.Frame F} {s : Search.Labels} {p : Mouth.Scale}
    {d : 0 < δ}
local notation "Z" => Station.freshen t x
local notation "U" => Station.gridAt t x

theorem waiting (a : Consent.Active t x) (u : Renew.Fresh x (Study.span t)) (d : 0 < δ) :
    Station.Waiting d t x (Study.span t) := by
  have h : Renew.Fresh x (200*Study.span t) := by
    have v : Study.span t ≤ 200*Study.span t := by omega
    exact ⟨u.span.trans v,fun i => (u.short i).trans v,u.thin.trans v,u.empty⟩
  have q : Station.State t x (Study.span t) :=
    ⟨a.stored,a.sums,h.light (by have := (Study.sup t).2.2.1; omega)
      (a.stored.full.reader_ready a.sums),a.ready.toPrepared⟩
  refine ⟨⟨q,a.ready.simple⟩,a.nonempty,?_⟩
  apply Bool.eq_false_iff.mpr
  intro e
  have r := a.ready.exhausted _ _ (q.correct d a.nonempty false).1
  exact (ne_of_lt (Station.fewer d e)) (congrArg Finset.card r)

variable (q : Station.Waiting d t x (Study.span t))
include q

theorem waits : Consent.Board t Z (window t Z) (duration t Z) U := by
  let m := Chart.renew (Renew.page t x x.1.1) x.2.2
  exact consent q.prepared (q.current.stay.filled (m:=m)) (q.current.stay.rank (m:=m))

theorem support :
    Timeline.Track.Wide.Supported (Motion.axes (task t Z s p))
      (Motion.clock (task t Z s p)) (Station.seed t x)
      (Motion.top (task t Z s p) 1) (200*Study.span t) := by
  have m := q.stock (shape t)
  have v := q.seeded (shape t)
  have u := Station.high_lo t x
  refine ⟨fun i _ => (m.clean i).thin,m.mass,?_,v.init,v.limit⟩
  intro i
  exact (m.ink i).trans (show 12*t.rows+2 ≤ 16*Station.high t x by omega)

theorem budget_grid :
    ((Digit.width Z:ℝ)+1)*((Digit.height Z:ℝ)+1) ≤ fee δ t Z :=
  (le_add_of_nonneg_right (by positivity)).trans (work.trans work_le)

theorem rate_bound :
    Window.Wide.drivePrice δ 6 (Station.jobAt t x) (Station.high t x) (200*Study.span t)
      ≤ Station.rate δ (h₀ t) (Study.span t) (h₀ t) :=
  q.large_price (shape t) le_rfl

theorem extra : fee δ t Z ≤ Station.rate δ (h₀ t) (Study.span t) (h₀ t) :=
  (fee_le (waits q) d).trans (Station.rate_mono (slots t Z).2)

end Glide
end NR15.Root.High
