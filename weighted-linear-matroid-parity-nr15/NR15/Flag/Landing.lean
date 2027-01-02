import NR15.Flag.Station

/-! The stationary failing search prepares a full horizon for an
individual move. On an ordinary move the same frame suffices for
the capped horizon. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Consent
open NR53 NR53.Branched NR53.Forest NR53.Phase
open Finset Locations
variable {F : Type} [Field F] [DecidableEq F]
  {t : Digit.Stage F} {s : Digit.Frame F} {n h b M : ℕ}
  {G : Locations t.rows (tree t s).1 (count (tree t s)+1)} {f : Fin (count (tree t s)+1) → ℕ}

def fullPeriod (t : Digit.Stage F) (s : Digit.Frame F) := Events.horizon (job t s)
def duration (t : Digit.Stage F) (s : Digit.Frame F) (h : ℕ) :=
  if scarce t s then fullPeriod t s else period t s h
def goal (t : Digit.Stage F) (s : Digit.Frame F) (M : ℕ) :=
  Motion.result (plan t s M)
def land (t : Digit.Stage F) (s : Digit.Frame F) (h : ℕ) :=
  goal t s (duration t s h)

variable (a : Sites t s G f)
include a
local notation "A" => t.array.matrix
local notation "B" => Snapshot.chosen (t.read s)
local notation "S" => Snapshot.live (t.read s)
local notation "D" => Snapshot.dual (t.read s)
local notation "X" => job t s
local notation "Y" => plan t s (fullPeriod t s)
local notation "V" => t.read (goal t s (fullPeriod t s))

theorem Sites.eligible : Events.Eligible X :=
  Events.eligible a.forest masks a.depot a.valid a.limits

theorem Sites.complete : Decision.delta X (fullPeriod t s) = extent X :=
  min_eq_right a.eligible.upper

theorem Sites.exceptional (z : scarce t s = true) :
    (V).dual = G.move D (G.width S f) := by
  obtain ⟨_,k,⟨_,w⟩,e⟩ := bounded a.forest masks a.depot a.valid a.limits
  rw [ite_eq_left (a.special.mp z)] at w
  refine (a.effect (M:=fullPeriod t s)).trans ?_
  have c : Motion.horizon Y = f k := a.complete.trans e
  congr 1
  funext i
  unfold Locations.width
  split
  · rw [c]; exact min_eq_right (w _ (by assumption))
  rfl

theorem Sites.arrives (q : Renew.Fresh s (200*n)) (l : 2 ≤ 200*n) (M : ℕ) :
    Station.State t (goal t s M) n :=
  ⟨(a.fit (M:=M)).stored_out,(a.fit (M:=M)).sums a.working.sums,
    q.moved (x:=plan t s M) l (a.fit (M:=M)) a.working.sums,a.prepared⟩

omit a

theorem Active.arrives (z : Active t s) (q : Renew.Fresh s (200*n)) (l : 2 ≤ 200*n) (M : ℕ) :
    Station.State t (goal t s M) n := by
  obtain ⟨_,_,j⟩ := z.sites
  exact j.arrives q l M

theorem Active.prepared (z : Active t s) (M : ℕ) :
    Snapshot.Prepared t.array.matrix t.charge (t.read (goal t s M)) := by
  obtain ⟨_,_,j⟩ := z.sites
  exact j.prepared

end NR15.Flag.Consent

namespace NR15.Flag.Station
open NR53 NR53.Branched NR53.Substitute.Pool NR53.Ordinary
open Renew Consent Finset
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ}
  {t : Digit.Stage F} {s : Digit.Frame F} {n h b : ℕ}

def movedFrame (t : Digit.Stage F) (s : Digit.Frame F) (h : ℕ) := land t (freshen t s) h
def wide (t : Digit.Stage F) (s : Digit.Frame F) := scarce t (freshen t s)
def moved (d : 0 < δ) (t : Digit.Stage F) (s : Digit.Frame F) (h : ℕ) :=
  finish d t (movedFrame t s h) (wide t s)
def step (d : 0 < δ) (t : Digit.Stage F) (s : Digit.Frame F) (h : ℕ) :=
  if hit d t s false then finish d t s false else moved d t s h

structure Waiting (d : 0 < δ) (t : Digit.Stage F) (s : Digit.Frame F) (n : ℕ) : Prop where
  current : Trimmed t s n
  active : 0 < (t.read s).live.card
  idle : hit d t s false = false

variable {d : 0 < δ} (y : Waiting d t s n)
include y

theorem Waiting.ready : Snapshot.Ready t.array.matrix t.charge (t.read s) :=
  ⟨y.current.prepared,Consent.vertices ..,y.current.simple,
    y.current.toState.idle d y.active y.idle⟩
theorem Waiting.prepared : Active t (freshen t s) :=
  ⟨y.current.stay.stored,y.ready,y.active,
    fresh_sums (m:=Chart.renew (page t s s.1.1) s.2.2)⟩
theorem Waiting.after (l : t.rows ≤ h*h) (p : t.pairs+h*h ≤ n) :
    State t (movedFrame t s h) n :=
  y.prepared.arrives (y.current.stay.fresh l p) (by have := t.bounds;omega) _

theorem Waiting.final (l : t.rows ≤ h*h) (p : t.pairs+h*h ≤ n) :
    Trimmed t (moved d t s h) n :=
  (y.after l p).trimmed d y.active (wide t s) l p

omit y in
theorem Trimmed.progress (q : Trimmed t s n) (a : 0 < (t.read s).live.card)
    (d : 0 < δ) (l : t.rows ≤ h*h) (p : t.pairs+h*h ≤ n) :
    Trimmed t (step d t s h) n ∧ (t.read (step d t s h)).live ⊆ (t.read s).live := by
  unfold step
  split
  · exact ⟨q.trimmed d a false l p,q.down d a false⟩
  next k =>
    have w : Waiting d t s n := ⟨q,a,Bool.eq_false_iff.mpr k⟩
    exact ⟨w.final l p,(w.after l p).down d a (wide t s)⟩

end NR15.Flag.Station

