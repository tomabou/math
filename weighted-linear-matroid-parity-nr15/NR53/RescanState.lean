import NR53.RivalLeg
import NR53.AdaptSlots
import NR53.PrefixRounds

/-! One ordinary call and a physical restart at exactly the same singleton prices. The fixed settings consist of dimensions, scale, entry count, marks and the set of observed IDs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}

abbrev Settings := (ℕ × ℕ) × (ℕ × ℕ) × Mem Bool × Mem Bool
abbrev State (F : Type) := Answer × Restart.Resumed F

def selected (a : Settings) (s : State F) := chosen a.1.2 s.1.1
def live (a : Settings) (s : State F) := chosen a.1.1 s.1.2
def marked (a : Settings) := chosen a.1.2 a.2.2.1
def visible (a : Settings) := chosen a.1.2 a.2.2.2
def radius (a : Settings) := a.2.1.1^8
def errorCount (a : Settings) (s : State F) :=
  mismatch (selected a s) (marked a) (visible a)

def query (a : Settings) (s : State F) :=
  requestAt s.2.1.1 s.2.2 a.1.1 a.1.2 s.1 (a.2.1.1,a.2.1.2,false)

def call (a : Settings) (s : State F) := dispatch (query a s).plan
def answer (d : Reader F) (a : Settings) (s : State F) := d (query a s)

def reload (a : Settings) (s : State F) (b : Readout F) :=
  sheet a.1.1 a.1.2 s.2.1.1 s.2.1.2.2 s.1 b.2 s.2.1.2.1

def book (d : Reader F) (a : Settings) (s : State F) :=
  reload a s (answer d a s)

def update (d : Reader F) (a : Settings) (s : State F) : State F :=
  ((answer d a s).2,Restart.resume (book d a s))

def height (s : State F) := s.2.1.1.1.1.1.1.2
def width (s : State F) := s.2.1.1.1.1.1.1.1

/-! The paid decoder is quantified once, before the state and all semantic witnesses. Its domain includes inputs prepared without making another numerical move. -/
section
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}

def Admissible (z : Reading F) :=
  ∃ (j : ℕ) (E : Mat F z.rows z.pairs) (c : Fin z.pairs → ℤ) (P : Prices z.rows j),
    z.Fits E c P

structure Decoder (k : ℕ) (δ : ℝ) (d : Reader F) : Prop where
  exact : ∀ (z : Reading F) {j : ℕ} {E : Mat F z.rows z.pairs} {c : Fin z.pairs → ℤ}
    {P : Prices z.rows j}, z.Fits E c P → Report k z.plan E c P (d z)
  paid : Paid F (fun i : {z : Reading F // Admissible z} => i.val)
    (fun i => d i.val) (fun i => Reading.bill k δ i.val)

structure Current (a : Settings) (A : Mat F a.1.1 a.1.2)
    (w : Fin a.1.2 → ℤ) (L : Prices a.1.1 h) (s : State F) : Prop where
  valid : Feasible A w L (selected a s) (live a s)
  full : Branched.Full A w L (selected a s) (live a s) s.1 s.2.1 s.2.2
  ordered : anchored s.2.1.1
  sums : Rounds.Summed s.2.1.1
  rows : 5*height s ≤ a.2.1.1^12
  entry : (live a s).card ≤ a.2.1.2

structure Open (a : Settings) (A : Mat F a.1.1 a.1.2)
    (w : Fin a.1.2 → ℤ) (L : Prices a.1.1 h) (s : State F) : Prop
    extends Current a A w L s where
  live_pos : 0 < (live a s).card
  nearby : errorCount a s < radius a

theorem Open.fits (q : Open a A w L s) : (query a s).Fits A w L :=
  q.full.toGenuine.documented.read q.valid (card_pos.mp q.live_pos) q.rows

theorem Open.start (q : Open a A w L s) :
    (call a s).1.s = (live a s).card := by
  obtain ⟨_,_,_,_,_,u⟩ := q.fits
  exact units_in u

theorem Open.report (q : Open a A w L s) (v : Decoder k δ d) :
    Report k (query a s).plan A w L (answer d a s) :=
  v.exact _ q.fits

end

end NR53.Branched.Rescan
