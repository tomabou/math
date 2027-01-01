import FastLDMI.Blocking.Pipe.Tier.Placard

/-! Access laws for the three scalar fields of one stored classification. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section


open Sum Global.Finder Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [Fintype T] [Fintype I]
  [DecidableEq T] [DecidableEq I] {N n i j k m w q C G p r : ℕ}
  {s : Slots (Axes T I)} {H D E U Z : Finset (Axes T I)}
  {B : Matrix (Axes T I) (Axes T I) K} {x y z : Axes T I}
  {S R : Finset T} {o : Board T (Axes T I) N} {u v : Fin N}
  {Q W F J L P : Finset (Fin N)}

namespace Tips

variable (ll : Axis (Axes T I))

variable (o : Board T (Axes T I) N) (s : Slots (Axes T I)) (H : Finset (Axes T I))

def front (o : Board T (Axes T I) N) (x : Axes T I) := o.place (Track.hub x)
def rear (o : Board T (Axes T I) N) (x : Axes T I) := o.place (Track.endpt x)

@[simp] theorem locked (x : Axes T I) :
    (latch ll o s H).lock (front o x) ↔ Heavy s H x := by
  simp [latch,front,Track.hub,classify]

@[simp] theorem unlatch (x : Axes T I) : (latch ll o s H).lock (rear o x) = false := by
  simp [latch,rear,Track.endpt,classify]

@[simp] theorem connection (x : Axes T I) :
    (latch ll o s H).arm (front o x) = rear o (prior ll s x) := by
  simp [latch,front,Track.hub,classify,prior,rear]

@[simp] theorem pay_front (x : Axes T I) :
    (latch ll o s H).paid (front o x) ↔ ¬Heavy s H x := by
  simp [latch,front,Track.hub,classify];tauto

@[simp] theorem pay_rear (x : Axes T I) :
    (latch ll o s H).paid (rear o x) ↔ ¬Heavy s H x := by
  simp [latch,rear,Track.endpt,classify];tauto

@[simp] theorem pay_single (x : T) :
    (latch ll o s H).paid (o.place (inl x)) = true := by
  simp [latch,classify]

theorem reverse_lock (u : Fin N) (w : (latch ll o s H).lock u) :
    ∃ x, u = front o x ∧ Heavy s H x := by
  simp only [latch,classify] at w
  split at w
  next i p => exact ⟨i,((o.check _ _).mp p).symm,of_decide_eq_true w⟩
  all_goals contradiction

end Tips

end
end FastLDMI.Blocking.Tree.Tier
