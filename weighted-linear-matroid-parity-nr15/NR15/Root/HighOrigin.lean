import NR15.Tier.PrimeBare
import NR15.Root.HighSurveyCost
import NR15.Crest.Marked
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Dawn
open NR15.Digit
open NR15.Digit.Prime (Started opened dimensions)
open NR53 NR53.Phys NR53.Skew NR53.Front NR53.Wedge NR53.Branched
open NR53.Phase NR53.Ordinary NR53.Packing Finset Matrix
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p n h : ℕ}
  {J : Selection p} {S : Selection r} {A B : Mat F r p}
  {L : Prices r h} {c : Fin p → ℤ}

open NR53.Substitute.Pool
variable (t : Stage F)

def data (t : Stage F) := Range.prep t.task
def axial (t : Stage F) := Range.axial (data t)
def origin (t : Stage F) := allUnits (Range.normalized (data t))
def surface (t : Stage F) := Prime.chartAt (origin t) (axial t).2.1 (axial t).2.2

def label (t : Stage F) : Chart.Marks F :=
  tab (0,0,0,0) t.pairs (Prime.pair (data t).1 (Range.left (data t)))

def readyTree : Tree.Layout t.rows t.a.2.2.2 := by
  have e : (univ : Selection t.rows).card % 2 = 0 := by
    rw [card_univ,Fintype.card_fin]
    have := t.stamp.basis.2; unfold Stage.rows; omega
  let q := Forest.regions t.rows t.a.2.2.2 univ t.compact.nest t.weak.odd
    t.compact.simple e t.bounds.2.1
  exact ⟨q.choose,q.choose_spec.1,q.choose_spec.2.1,q.choose_spec.2.2⟩

theorem correct :
    Legs.Correct (data t).1 (axial t) ∧ Range.Strong t.first.dual (origin t).1.matrix
      (fun j => (axial t).2.2 (2*j.1.val+leg j.2)) ∧
    ∃ q : Fin t.pairs → Fin t.rows, (∀ i, (q i).val = Range.left (data t) i.val) ∧
      (origin t).1.matrix = Legs.table t.array.matrix q :=
  Range.corrected (x:=t.task) (readyTree t) t.bounds.2.1 t.weak t.compact.nest

theorem marks :
    ∃ U : Chart.Change F t.pairs, Chart.Shows (label t) U ∧
      Chart.rewriteMat t.array.matrix U = (origin t).1.matrix := by
  obtain ⟨q,g,y⟩ := (correct t).2.2
  refine ⟨Prime.change t.array.matrix q,?_,(Prime.mat_eq _ _).trans y.symm⟩
  intro z
  funext ⟨i,b⟩
  change Chart.run (label t i.val) (z (i,false)) (z (i,true)) b =
    Chart.run (Prime.unitMap t.array.matrix q i) (z (i,false)) (z (i,true)) b
  rw [label,tab_in _ _ i.isLt,Prime.pair,←g i]
  rfl

def frame (t : Stage F) : Digit.Frame F :=
  (((origin t).2,t.a.2.2.2.2,surface t,prepareLedger t.pairs (surface t)),
    (fun _ => false),label t)

theorem empty : (origin t).1.decode (origin t).2.1 = ∅ := by
  simp [origin,allUnits,Input.decode]
  rfl

theorem live : singles (origin t) = univ := by
  ext i
  simp [origin,allUnits,singles]

theorem start : Started (origin t) t.array.matrix t.first.dual (surface t) := by
  obtain ⟨h,l⟩ := (correct t).1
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
  obtain ⟨U,m,q⟩ := marks t
  refine ⟨U,m,?_⟩
  change Chart.AlignedAt (Chart.rewriteMat t.array.matrix U) ∅ univ _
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

theorem ready : Opened t.array.matrix t.charge (t.read (frame t)) (frame t) := by
  rw [read]; exact opened_frame t

theorem marked : Crest.Marked t (frame t) := by
  have q := (fresh t).light (Tier.Study.sup t).2.2.1 ((ready t).full.reader_ready (sums t))
  have z : Tier.Study.span t ≤ 200*Tier.Study.span t := by omega
  exact ⟨⟨(ready t).toStored,sums t,⟨q.mass.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ z) (logFactor_mono z)),
    q.lengths.trans (Nat.mul_le_mul_left _ (logFactor_mono z))⟩,(ready t).prepared⟩,
    by rw [read];rfl,(ready t).unique⟩

end NR15.Root.High.Dawn
