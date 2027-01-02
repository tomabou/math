import NR15.Tier.StudyColor
import NR15.Tier.StudyTraffic
import NR15.Flag.Turn

/-! A stationary reconstruction supplies the complete interior
matrix and the initial order for the long source motion. Its marks
come from this very reconstruction, while the chosen pairs and
their charges stay unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Branched NR15.Digit NR15.Flag.Renew
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}

def reset (t : Stage F) (x : Digit.Frame F) := turn t x x.1.1
def ranked (t : Stage F) (x : Digit.Frame F) := Flag.Renew.order t x x.1.1
abbrev pageAt (t : Stage F) (x : Digit.Frame F) := page t x x.1.1

namespace Completed
variable (b : Completed t x)
include b

theorem stay : Allowed t x x.1.1 := .stay b.openFrame.toStored b.openFrame.prepared b.sums

theorem reset_ok : Completed t (reset t x) :=
  ⟨⟨b.stay.stored,b.openFrame.prepared,b.openFrame.unique⟩,
    fresh_sums (m:=Chart.renew (pageAt t x) x.2.2),b.empty⟩

theorem pristine : Fresh (reset t x) (span t) :=
  b.stay.pristine (m:=Chart.renew (pageAt t x) x.2.2) le_rfl

theorem thin : Thin t (reset t x) :=
  ⟨b.reset_ok,b.pristine.light (sup t).2.2.1 (b.reset_ok.full.reader_ready b.reset_ok.sums)⟩

theorem matrix : Window.Stored (depot (reset t x)) (ranked t x).1 :=
  b.stay.filled (m:=Chart.renew (pageAt t x) x.2.2)

theorem order (m : ℕ) : Window.Preferred (depot (reset t x)) (ranked t x).2 m :=
  b.stay.rank (m:=Chart.renew (pageAt t x) x.2.2) m

end Completed
end NR15.Tier.Study
