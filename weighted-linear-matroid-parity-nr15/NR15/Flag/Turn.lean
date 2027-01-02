import NR15.Flag.OracleShape
import NR15.Chart.Resume
import NR15.Chart.Fee

/-! A complete paid reconstitution of a stationary basis or a
changed basis. All four field coefficients that preserve the real
chart are computed from the same physical history. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Renew
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Ordinary.Answer}
  {δ : ℝ} {h n q : ℕ}

def turn (t : Digit.Stage F) (s : Digit.Frame F) (u : Ordinary.Answer) :=
  fresh t s u (Chart.renew (page t s u) s.2.2)
def data (t : Digit.Stage F) (s : Digit.Frame F) (u : Ordinary.Answer) :=
  (Digit.bare (turn t s u),order t s u)
def fullData (t : Digit.Stage F) (s : Digit.Frame F) (u : Ordinary.Answer) :=
  ((turn t s u).1.2.2.1,Restart.slotInput (page t s u))

theorem Allowed.stored (a : Allowed t s u) :
    Digit.Stored t.array.matrix t.charge (t.read (turn t s u)) (turn t s u) :=
  (a.success (Chart.Tracks.resumed a.initial.full a.initial.tracks (masks t u) a.changes)).1

theorem Allowed.smaller (a : Allowed t s u) :
    Digit.height (turn t s u) ≤ Digit.height s ∧ Digit.width (turn t s u) ≤ Digit.width s :=
  (a.success (Chart.Tracks.resumed a.initial.full a.initial.tracks (masks t u) a.changes)).2

theorem Allowed.fresh (a : Allowed t s u) (r : t.rows ≤ h*h) (p : t.pairs+h*h ≤ n) :
    Fresh (turn t s u) (200*n) := a.pristine (by omega)

theorem Allowed.small (a : Allowed t s u) (r : t.rows ≤ h*h) (p : t.pairs+h*h ≤ n) :
    Small (turn t s u) (200*n) :=
  (a.fresh r p).light (by have := t.bounds;omega) (a.stored.full.reader_ready (fresh_sums (m:=Chart.renew (page t s u) s.2.2)))

variable {T : I → Digit.Stage F} {X : I → Digit.Frame F} {U : I → Ordinary.Answer}
  {H N Q : I → ℕ}

theorem paid_maps (d : 0 < δ) (a : ∀ i, Allowed (T i) (X i) (U i)) :
    Paid F (fun i => input (T i) (X i) (U i))
      (fun i => Chart.renew (page (T i) (X i) (U i)) (X i).2.2)
      (fun i => time δ (T i) (X i)) := by
  have g := fun i => (a i).supported.runs
  have w := fun i => (a i).prices d
  exact ((read_page d a).pair Paid.input.fst.snd.snd.snd).seq
    (Chart.paid_renew _ _ g (fun i => (w i).1) (fun i => (w i).2))

theorem paid_turn (d : 0 < δ) (a : ∀ i, Allowed (T i) (X i) (U i)) :
    Paced F (fun i => input (T i) (X i) (U i))
      (fun i => data (T i) (X i) (U i))
      (fun i => time δ (T i) (X i)) (fun i => lag (X i)) :=
  merge d a ((paid_maps d a).paced _)

theorem paid_full (d : 0 < δ) (a : ∀ i, Allowed (T i) (X i) (U i)) :
    Paced F (fun i => input (T i) (X i) (U i))
      (fun i => fullData (T i) (X i) (U i))
      (fun i => time δ (T i) (X i)) (fun i => lag (X i)) := by
  have g := fun i => (a i).supported
  have w := Restart.control_snapshot d _ (fun i => (g i).ready)
    (fun i => (g i).runs) (fun i => (g i).valid)
  exact ((read_page d a).paced _).seq ((w.mono (fun i => ((a i).billing d).time)).cap
    (fun i => ((a i).billing d).read))

theorem run (d : 0 < δ) (a : ∀ i, Allowed (T i) (X i) (U i))
    (r : ∀ i, (T i).rows ≤ H i * H i) (p : ∀ i, (T i).pairs+H i*H i ≤ N i)
    (z : ∀ i, Small (X i) (200*N i)) (b : ∀ i, H i ≤ Q i * Q i) :
    Paced F (fun i => input (T i) (X i) (U i))
      (fun i => data (T i) (X i) (U i))
      (fun i => bill δ (H i) (N i) (Q i)) (fun i => logFactor (200*N i)) :=
  ((paid_turn d a).mono (fun i => (a i).rate (r i) (p i) (z i) (b i) d)).cap
    (fun i => (a i).lag_le (r i) (p i))

end NR15.Flag.Renew

