import Rank2.UniformForest.Survey
import Rank2.UniformForest.State

/-! The advice for a single scan of the projected tables, keyed by physical roots. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}



variable {s : Saved m p} {d : Slots.Book m m} {a : Notes m p}


structure Record (m p : ℕ) where
  guide : Vector (Reply m p) m
  ancestors : Navigation.Lifts m

noncomputable def Record.view (Y : Memory m p) (v : Record m p) : Y.Advice :=
  (fun i => v.guide.get (atRoot Y i),v.ancestors.read)

def charge (m : ℕ) := Navigation.charge m + (m*8+1+1+1) + 1

@[macro_inline] def teach (t : Reader q c b) (f : EC u c w)
    (hc : w+2 ≤ c) (ha : 528 ≤ c) (hg : s.Grouped d)
    (he : Coded s.model.stamp a) :
    Marks (s.model.teach q u) (Record.view s.model) c (charge m) :=
  (Navigation.ancestors A c s.ok).chain (b':=m*8+1+1+1) (fun x =>
    (survey t f hc ha hg he).chain (b':=1) fun y => Marks.atom ⟨y,x⟩ rfl le_rfl)

@[noinline, nospecialize] def issue (s : State m p) (d : Slots.Book m m)
    (hg : s.saved.Grouped d) (g : Guard (Circuit.Reader A (Key m (Channel p) Unit)))
    (e : Guard (Code A (Forecast.Rows m))) (t : Reader g.spec c b) (f : EC e.spec c w)
    (hc : w+2 ≤ c) (ha : 528 ≤ c)
    (h : K → ℕ) (y : Storage A K) :=
  (teach t f hc ha hg s.coded).run h y

@[noinline, nospecialize] def taught (s : State m p) (d : Slots.Book m m)
    (hg : s.saved.Grouped d) (g : Guard (Circuit.Reader A (Key m (Channel p) Unit)))
    (e : Guard (Code A (Forecast.Rows m))) (t : Reader g.spec c b) (f : EC e.spec c w)
    (hc : w+2 ≤ c) (ha : 528 ≤ c) :
    Marks (s.model.teach g.spec e.spec) (Record.view s.model) c (charge m) where
  run h y := issue s d hg g e t f hc ha h y
  ok := (teach t f hc ha hg s.coded).ok
  same := (teach t f hc ha hg s.coded).same

end Queue
end Rank2.UniformForest
