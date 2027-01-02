import NR15.Tier.PrimeChart
import NR15.Tier.StudyRecord
import NR15.Root.Initial
/-! The initial frame of a digit, before any optimization calls. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Prime
open NR53 NR53.Phys NR53.Skew NR53.Front NR53.Wedge NR53.Branched
open NR53.Phase NR53.Ordinary NR53.Packing Finset Matrix
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p n h : ℕ}
  {J : Selection p} {S : Selection r} {A B : Mat F r p}
  {L : Prices r h} {c : Fin p → ℤ}

open NR53.Substitute.Pool
variable (t : Stage F)

def data (t : Stage F) := Launch.data t.task
def axial (t : Stage F) := Legs.beginTable (data t)
def origin (t : Stage F) := allUnits (Legs.normalized (data t))
def surface (t : Stage F) := chartAt (origin t) (axial t).2.1 (axial t).2.2

def frame (t : Stage F) : Digit.Frame F :=
  (((origin t).2,t.a.2.2.2.2,surface t,prepareLedger t.pairs (surface t)),
    (fun _ => false),labels (data t))

theorem empty : (origin t).1.decode (origin t).2.1 = ∅ := by
  simp [origin,allUnits,Input.decode]
  rfl

theorem live : singles (origin t) = univ := by
  ext i
  simp [origin,allUnits,singles]

theorem start : Started (origin t) t.array.matrix t.first.dual (surface t) := by
  obtain ⟨h,l⟩ := Legs.correct (data t) t.first.dual t.bounds.2.1 (fun _ => rfl) t.weak
  exact opened (s:=origin t) (u:=(axial t).2.1) (v:=(axial t).2.2) h l (empty t) (live t)

theorem start_eq :
    Branched.Full t.array.matrix (markedCost t.charge ∅) t.first.dual ∅ univ
      (origin t).2 (surface t) (prepareLedger t.pairs (surface t)) ∧
    Chart.AlignedAt (origin t).1.matrix ∅ univ (surface t) ∧ Chart.Sides (∅ : Selection t.pairs) (surface t) := by
  have u := (start t).full
  have v := (start t).aligned
  have w := (start t).sides
  rw [empty,live] at u v
  rw [empty] at w
  have he : (origin t).1.weight = markedCost t.charge ∅ := t.work
  rw [he] at u
  exact ⟨u,v,w⟩

theorem read : t.read (frame t) = t.first := by
  have a : chosen t.rows (fun _ => true) = univ := by ext; simp
  have b : Forest.count t.a.2.2.2 = t.a.2.2.2.1 :=
    (Forest.live_count t.rows t.a.2.2.2).symm.trans t.length
  change Snapshot.mk (chosen t.pairs (fun _ => false)) (chosen t.rows (fun _ => true))
    (chosen t.pairs (fun _ => false)) (readTree t.rows t.a.2.2.2)
    (Forest.count t.a.2.2.2+1) = _
  rw [chosen_empty,a,b]
  rfl

theorem size :
    Digit.height (frame t) ≤ 2*t.rows ∧ Digit.width (frame t) ≤ 2*(t.pairs+t.rows) :=
  dimensions (s:=origin t) (units_valid _)

theorem opened_frame : Opened t.array.matrix t.charge t.first (frame t) := by
  obtain ⟨f,g,a⟩ := start_eq t
  refine ⟨⟨read t,f,(start t).ordered,a,?_,(size t).1,(size t).2⟩,
    t.prepared,Root.start_noNeutral _ _ _⟩
  obtain ⟨U,m,q⟩ := marks (data t) t.first.dual t.bounds.2.1 (fun _ => rfl)
  refine ⟨U,m,?_⟩
  change Chart.AlignedAt (Chart.rewriteMat (data t).1.matrix U) ∅ univ _
  rw [q]
  exact g

theorem sums : Sums (frame t) := by
  intro i _ q a
  exact (Nat.not_lt_zero q a).elim

theorem fresh : Flag.Renew.Fresh (frame t) (20*(t.pairs+t.rows)) := by
  have w := (size t).2
  refine ⟨by omega,fun _ => Nat.zero_le _,?_,fun _ => Archive.ClearTail.blank⟩
  unfold branches Phys.Reader.Collect.mass
  rw [sum_eq_zero (fun i _ => Phys.Reader.Collect.score_zero i rfl)]
  exact Nat.zero_le _

end NR15.Digit.Prime
