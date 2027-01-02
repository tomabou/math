import NR15.Flag.Conveyor
import NR15.Flag.Transition
import NR53.Issued

/-! Applying one trial to the digit interface. The frame can have
arbitrary observation bits. Motion is licensed by the current costs
and the absence of a strictly positive tight consumption. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Consent
open NR53 NR53.Branched NR53.Forest NR53.Phase
open Finset Locations
variable {F : Type} [Field F] [DecidableEq F]

def tree (t : Digit.Stage F) (s : Digit.Frame F) := Digit.tree t.a.2.2.2.1 s
def read (t : Digit.Stage F) (s : Digit.Frame F) := t.read s
def rates (t : Digit.Stage F) (s : Digit.Frame F) := Digit.weights s t.array
def job (t : Digit.Stage F) (s : Digit.Frame F) : Branched.Job F :=
  (Forest.request t.rows t.pairs (rates t s) (tree t s) s.1.1.2,s.1.2.2.1.1)
def plan (t : Digit.Stage F) (s : Digit.Frame F) (M : ℕ) : Motion.Task F :=
  ((t.rows,Decision.lift (job t s) (Decision.delta (job t s) M)),s)

def scarce (t : Digit.Stage F) (s : Digit.Frame F) : Bool :=
  (planTo (job t s).1 0).1.2

structure Active (t : Digit.Stage F) (s : Digit.Frame F) : Prop where
  stored : Digit.Stored t.array.matrix t.charge (t.read s) s
  ready : Snapshot.Ready t.array.matrix t.charge (t.read s)
  nonempty : 0 < (t.read s).live.card
  sums : Digit.Sums s

variable {t : Digit.Stage F} {s : Digit.Frame F} {M : ℕ}
local notation "R" => t.rows
local notation "P" => t.pairs
local notation "T" => tree t s
local notation "U" => t.read s
local notation "X" => job t s
local notation "B" => Snapshot.chosen (t.read s)
local notation "S" => Snapshot.live (t.read s)
local notation "D" => Snapshot.dual (t.read s)
local notation "A" => t.array.matrix
local notation "W" => markedCost t.charge (Snapshot.marks (t.read s))

structure Sites (t : Digit.Stage F) (s : Digit.Frame F)
    (G : Locations t.rows (tree t s).1 (count (tree t s)+1))
    (f : Fin (count (tree t s)+1) → ℕ) : Prop where
  working : Active t s
  forest : ForSet t.rows (tree t s) (t.read s).live G
  choices : G.Maxima t.array.matrix (markedCost t.charge (t.read s).marks)
    (t.read s).dual (t.read s).chosen (t.read s).live f

theorem Active.sites (a : Active t s) : ∃ G f, Sites t s G f := by
  have q := a.ready
  have k := q.valid.basis.2
  have c := t.full.2
  rw [card_empty] at c
  have parity (u v w d : ℕ) (a : 2*u+v=d) (b : 2*w+0=d) : v%2=0 := by omega
  obtain ⟨G,g⟩ := Forest.layout R T S q.nested q.valid.odd q.simple (parity _ _ _ _ k c) a.nonempty
  obtain ⟨f,w⟩ := all_endpoints g.fits q.coherent q.valid q.exhausted t.full g.reduced
  exact ⟨G,f,a,g,w⟩

theorem masks (i : Fin t.rows) : s.1.1.2 i.val = true ↔ i ∈ S :=
  Substitute.Pool.chosen_iff.symm

theorem charged (t : Digit.Stage F) (s : Digit.Frame F) :
    (fun i : Fin t.pairs => rates t s (Fin.val i)) = markedCost t.charge (t.read s).marks :=
  funext (t.read_charge s)

variable {G : Locations t.rows (tree t s).1 (count (tree t s)+1)} {f : Fin (count (tree t s)+1) → ℕ}
variable (a : Sites t s G f)
include a
local notation "C" => (fun i : Fin t.pairs => rates t s (Fin.val i))
local notation "Y" => plan t s M
local notation "V" => t.read (Motion.result (plan t s M))

theorem Sites.depot :
    Ready A C B S D s.1.2.2.1.1 := by
  rw [charged]
  exact a.working.stored.full.ready

theorem Sites.valid : Feasible A C D B S := by
  rw [charged]
  exact a.working.ready.valid

theorem Sites.limits : G.Maxima A C D B S f := by
  rw [charged]
  exact a.choices

theorem Sites.capped : Decision.Exact X M :=
  Decision.exactness a.forest masks a.depot a.valid a.limits

theorem Sites.positive (h : 0 < M) : 0 < Motion.horizon Y :=
  lt_min h (bounded a.forest masks a.depot a.valid a.limits).1.pos

theorem Sites.effect : (V).dual =
    G.move D (G.width S (fun i => min (Motion.horizon Y) (f i))) :=
  Decision.next a.forest masks a.depot a.valid a.limits _

theorem Sites.fit : Motion.Fits A t.charge t.a.2.2.2.1 Y := by
  refine ⟨rfl,a.working.stored,fun i _ => ?_,?_⟩
  · exact Decision.charge a.forest masks a.depot a.valid a.limits (Motion.horizon Y) i
  change Feasible A W (V).dual B S
  rw [a.effect]
  exact (a.choices.apply a.forest.fits a.working.ready.valid (fun i _ => min_le_right _ _)).2

theorem Sites.special : scarce t s = true ↔ (G.nodes S).special (S).card :=
  a.forest.special masks

end NR15.Flag.Consent
