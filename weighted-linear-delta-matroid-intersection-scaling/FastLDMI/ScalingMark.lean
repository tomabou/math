import Std

/-!
# Scalar marks in the integer scaling algorithm

These definitions specify the sequence of marks at one coordinate. The two
counters summarize observations for the amortized proof. They are not auxiliary
input available to the algorithm. The bound applies at every finite prefix,
including the prefix ending inside the current interval.
-/

namespace FastLDMI.Scaling

/-- Number initially written at each coordinate of a digit, when at most
`J` observation intervals are allowed. -/
def base (J : Nat) := 2 * J + 2

/-- Magnification of the original integer costs. -/
def amplify (n J : Nat) := 10 * n * (base J + J + 1)

/-- Digit cost including the perturbation. -/
def price (b z : Int) := 4 * (b - z)

structure Mark where
  z : Int
  seen : Option Bool
  deriving DecidableEq, Repr

namespace Mark

/-- Re-start the observations without undoing the perturbation. -/
def restart (z : Int) : Mark := ⟨z, none⟩

/-- Only the first observation of the interval or a membership change costs
one unit of the observation budget. -/
def fresh (s : Mark) (cur : Bool) : Bool := !(s.seen == some cur)

def update (s : Mark) (cur : Bool) : Mark :=
  if s.fresh cur then ⟨if cur then s.z + 1 else s.z - 1, some cur⟩ else s

def rise (s : Mark) (cur : Bool) : Nat := if s.fresh cur && cur then 1 else 0

def fall (s : Mark) (cur : Bool) : Nat := if s.fresh cur && !cur then 1 else 0

@[simp] theorem fresh_restart (z : Int) (cur : Bool) :
    (restart z).fresh cur = true := by simp [restart, fresh]

@[simp] theorem seen_update (s : Mark) (cur : Bool) :
    (s.update cur).seen = some cur := by
  cases s with
  | mk z prev =>
    cases prev with
    | none => simp [update, fresh]
    | some p => cases p <;> cases cur <;> simp [update, fresh]

theorem charge (s : Mark) (cur : Bool) :
    s.rise cur + s.fall cur = if s.fresh cur then 1 else 0 := by
  unfold rise fall
  cases cur <;> cases s.fresh _ <;> decide

theorem delta (s : Mark) (cur : Bool) :
    (s.update cur).z = s.z + (s.rise cur : Int) - (s.fall cur : Int) := by
  unfold update rise fall
  cases cur <;> cases s.fresh _ <;> simp

/-- The orientation in which the current support is the origin. -/
def flipCost (w : Int) (cur : Bool) := if cur then -w else w

theorem flip_update (s : Mark) (cur : Bool) (b : Int) :
    flipCost (price b (s.update cur).z) cur =
      flipCost (price b s.z) cur + (if s.fresh cur then 4 else 0) := by
  unfold flipCost price update
  cases cur <;> cases s.fresh _ <;> simp <;> omega

/-- A single-coordinate version of the extra fee paid by a competitor. -/
theorem compare_update (s : Mark) (cur rival : Bool) (b : Int) :
    let old := price b s.z
    let new := price b (s.update cur).z
    (if rival then new else 0) - (if cur then new else 0) =
      (if rival then old else 0) - (if cur then old else 0) +
        (if s.fresh cur && (rival != cur) then 4 else 0) := by
  unfold price update
  cases cur <;> cases rival <;> cases s.fresh _ <;> simp <;> omega

/-- Inside a period the net displacement is zero or has the sign of the
most recently recorded membership. -/
def Within (z : Int) (s : Mark) : Prop :=
  match s.seen with
  | none => s.z = z
  | some true => s.z = z ∨ s.z = z + 1
  | some false => s.z = z ∨ s.z = z - 1

theorem within_restart (z : Int) : Within z (restart z) := rfl

theorem Within.update {z : Int} {s : Mark} (h : Within z s) (cur : Bool) :
    Within z (s.update cur) := by
  cases s with
  | mk u prev =>
    cases prev with
    | none => cases cur <;> simp [Within, Mark.update, fresh] at * <;> omega
    | some p => cases p <;> cases cur <;> simp [Within, Mark.update, fresh] at * <;> omega

theorem Within.bounds {z : Int} {s : Mark} (h : Within z s) :
    z - 1 ≤ s.z ∧ s.z ≤ z + 1 := by
  unfold Within at h
  split at h <;> omega

end Mark

/-- An observation log for one coordinate, with proof-only counters. -/
structure Record where
  s : Mark
  up : Nat
  down : Nat
  deriving DecidableEq, Repr

namespace Record

def start (z : Int) : Record := ⟨.restart z, 0, 0⟩

def observe (r : Record) (cur : Bool) : Record :=
  ⟨r.s.update cur, r.up + r.s.rise cur, r.down + r.s.fall cur⟩

def interval (r : Record) (xs : List Bool) : Record :=
  xs.foldl observe {r with s := .restart r.s.z}

def history (z : Int) (xss : List (List Bool)) : Record :=
  xss.foldl interval (start z)

theorem interval_bounds (r : Record) (xs : List Bool) :
    r.s.z - 1 ≤ (r.interval xs).s.z ∧ (r.interval xs).s.z ≤ r.s.z + 1 := by
  suffices h : ∀ a : Record, Mark.Within r.s.z a.s →
      Mark.Within r.s.z (xs.foldl Record.observe a).s by
    exact (h _ (Mark.within_restart r.s.z)).bounds
  induction xs with
  | nil => exact fun _ ha => ha
  | cons x xs ih => exact fun a ha => ih (a.observe x) (ha.update x)

def Balanced (z : Int) (r : Record) : Prop := r.s.z = z + (r.up : Int) - (r.down : Int)

theorem Balanced.observe {z : Int} {r : Record} (h : Balanced z r) (cur : Bool) :
    Balanced z (r.observe cur) := by
  simp only [Balanced, Record.observe, Mark.delta, Int.natCast_add] at *
  omega

theorem Balanced.interval {z : Int} {r : Record} (h : Balanced z r) (xs : List Bool) :
    Balanced z (r.interval xs) := by
  suffices p : ∀ a : Record, Balanced z a → Balanced z (xs.foldl Record.observe a) by
    exact p _ h
  induction xs with
  | nil => exact fun _ ha => ha
  | cons x xs ih => exact fun a ha => ih (a.observe x) (ha.observe x)

theorem history_balanced (z : Int) (xss : List (List Bool)) : Balanced z (history z xss) := by
  suffices p : ∀ r : Record, Balanced z r → Balanced z (xss.foldl interval r) by
    exact p _ (by simp [Balanced, start, Mark.restart])
  induction xss with
  | nil => exact fun _ hr => hr
  | cons x xs ih => exact fun r hr => ih (r.interval x) (hr.interval x)

theorem history_bounds (z : Int) (xss : List (List Bool)) :
    z - xss.length ≤ (history z xss).s.z ∧ (history z xss).s.z ≤ z + xss.length := by
  suffices p : ∀ r : Record,
      r.s.z - xss.length ≤ (xss.foldl interval r).s.z ∧
      (xss.foldl interval r).s.z ≤ r.s.z + xss.length by
    exact p (start z)
  induction xss with
  | nil => simp
  | cons x xs ih =>
    intro r
    have e := ih (r.interval x)
    have f := r.interval_bounds x
    simp only [List.foldl_cons, List.length_cons]
    omega

theorem history_down (z : Int) (xss : List (List Bool)) :
    (history z xss).down ≤ (history z xss).up + xss.length := by
  have e := history_balanced z xss
  unfold Balanced at e
  have f := history_bounds z xss
  omega

end Record

/-- The only numeric condition required of the final perturbation. -/
def BoundedMark (J : Nat) (z : Int) : Prop :=
  (base J : Int) - J ≤ z ∧ z ≤ (base J : Int) + J

theorem history_bounded {J : Nat} {xss : List (List Bool)} (h : xss.length ≤ J) :
    BoundedMark J (Record.history (base J) xss).s.z := by
  have e := Record.history_bounds (base J) xss
  unfold BoundedMark
  omega

theorem BoundedMark.nonneg {J : Nat} {z : Int} (h : BoundedMark J z) : 0 ≤ z := by
  unfold BoundedMark base at h
  omega

/-- The increment placed on one axis at the next digit is a nonnegative
multiple of four and is uniformly small. -/
theorem switch_bound {J : Nat} {z b b' : Int} (h : BoundedMark J z)
    (step : b' = 2 * b ∨ b' = 2 * b + 1) :
    let δ := price b' (base J) - 2 * price b z
    0 ≤ δ ∧ δ ≤ 4 * (1 + (base J : Int) + 2 * J) ∧ 4 ∣ δ := by
  unfold BoundedMark base at h
  unfold price base
  dsimp
  refine ⟨by omega, by omega, ?_⟩
  exact ⟨b' - ((2 * J + 2 : Nat) : Int) - 2 * (b - z), by omega⟩

end FastLDMI.Scaling
