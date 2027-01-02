import NR15.Port.Arrival
import NR15.Port.FromFile
import NR15.Tier.StudyScale
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}


def labelsFor (t : Stage F) (x : Digit.Frame F) :=
  guide (Digit.width x) t.pairs t.rows x.1.2.2.1.1 x.1.2.2.1.2.2 x.1.1

def press (x : Digit.Frame F) :=
  Branched.Restart.normalized x.1.2.2.1.1 x.1.2.2.1.2.1

def distribute (n d : ℕ) (Y : Branched.Restart.Labels) (q : Tableau F × Replace.Packet F)
    (a : Book F) : Data F :=
  ((index Y,spots Y,scroll n d Y q.1 q.2),a)

def issue (t : Stage F) (x : Digit.Frame F) : Data F :=
  distribute (Digit.width x) (Digit.height x) (labelsFor t x) (press x) (take x)

def start (t : Stage F) (x : Digit.Frame F) := issue t (Station.freshen t x)

def Ordered (u : Data F) := Canopy.Sorted u.1.2.2.1.width u.1.2.2.1.old

structure Polished (t : Stage F) (x : Digit.Frame F) : Prop
    extends Station.Trimmed t x (span t) where
  wide : Mast.Clean x

theorem polish (q : Station.Trimmed t x (span t)) : Polished t (Station.freshen t x) := by
  obtain ⟨a,_,b⟩ := Tier.Study.radius_bound t
  exact ⟨⟨⟨q.toState.stay.stored,Renew.fresh_sums,q.toState.stay.small a b,q.prepared⟩,
    q.simple⟩,Mast.clean q.toState.stay⟩

namespace Polished
variable (c : Polished t x)
include c

theorem extracted :
    Starting t.array.matrix (markedCost t.charge (t.read x).marks) (t.read x).dual (t.read x).chosen
      (t.read x).live (labelsFor t x) (Digit.width x) (Digit.height x) (press x).1 (press x).2 ∧
    Canopy.Sorted (Digit.width x) (press x).2 ∧
    (Bands.rowSet (Digit.width x) (press x).1.1.2.1).card = Digit.height x ∧
    (press x).2.1 ≤ 10*Digit.width x ∧
    Reduce.Peel.Trace (Digit.width x) (initialArchive x.1.2.2.1.1) (press x).2 :=
  found c.stored.full c.stored.ordered t.bounds.2.2.2.1

theorem records {a : Layout t.pairs (t.read x).live (Digit.width x)}
    (q : Names a (labelsFor t x).loc) :
    Chart.Recorded t.array.matrix (t.read x).chosen a (press x).1 x.2.2 := by
  obtain ⟨U,r,b⟩ := c.stored.tracks.recorded rfl q
  have e : readable (Digit.width x) (press x).1 =
      readable (Digit.width x) x.1.2.2.1.2.1 := Mast.original c.toState.stay c.wide
  exact ⟨U,r,by rw [e];exact b⟩

theorem orient {e : Reprice.Task (Ordinary.Name t.pairs (t.read x).live) (Digit.width x)}
    (q : Identified (labelsFor t x) e) (i : Fin t.pairs) :
    color e (leafBits (Digit.width x) (press x).1) ((layout e).leg (i,false)) = true ↔
      i ∈ (t.read x).chosen := by
  rw [color_eq (Restart.real_active e (show (layout e).leg (i,false) ∈ Restart.realm e from ⟨_,rfl⟩))]
  have h := c.stored.sides i
  change (press x).1.1.2.1 ((labelsFor t x).loc.1 i.val) = true ↔ _ at h
  rw [(Restart.Locates.loc q).tip] at h
  exact h

theorem limit (l : (press x).2.1 ≤ 10*Digit.width x) :
    (press x).2.1 ≤ 20000*span t*logFactor (span t)^3 := by
  apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos (logFactor_pos _) _))
  have : Digit.width x ≤ 2*(t.pairs+t.rows) := c.stored.span
  unfold Tier.Study.span
  omega

theorem bars {k : ℕ} (l : k ≤ 4*Digit.height x+2) :
    k ≤ 20000*t.rows*logFactor (span t)^3 := by
  apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos (logFactor_pos _) _))
  have a : Digit.height x ≤ 2*t.rows := c.stored.rows
  have := t.bounds.2.1
  omega

end Polished


end NR15.Port
