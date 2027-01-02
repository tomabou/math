import NR15.Ages.Opened

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ages


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR15.Spine
variable {i : ℕ} {Z S : Type}

open NR15.Boundary NR15.Ride
local notation "R" => radius t
local notation "A" => t.array.matrix
variable {U : t.Snapshot} {H K : Selection t.pairs} {b : Port.Book F}

variable {a l w p : ℕ}
local notation "C" => capital t n f
local notation "cube" => radius t * radius t * radius t

/-- w is the singleton count at the start of the current period.
i counts *days*, not look-ahead trials. -/
structure Period (t : Stage F) (n w i : ℕ) (V : t.Snapshot) : Prop where
  past : Age t n 1 i V V.marks
  days : i ≤ w/4
  down : V.live.card ≤ w
  up : w ≤ V.live.card + 2*i

theorem Period.start (e : Initial t V u n) :
    Period t n V.live.card 0 V := by
  have a := Age.start e 1
  rw [← e.aligned] at a
  exact ⟨a,Nat.zero_le _,le_rfl,le_rfl⟩

theorem Period.restart (a : Age t n 1 0 V V.marks) :
    Period t n V.live.card 0 V :=
  ⟨a,Nat.zero_le _,le_rfl,le_rfl⟩

theorem Period.more (x : Period t n w i V) (r : Advance t n f V X W Y k l q)
    (h : i+1 ≤ w/4) : Period t n w (i+1) W := by
  exact ⟨x.past.step r.history le_rfl,h,r.less.trans x.down,
    by have := x.up; have := r.lost; omega⟩

theorem Period.twice (x : Period t n w i V) : w ≤ 2*V.live.card := by
  have := x.days
  have := x.up
  omega

theorem Period.price (x : Period t n w i V) (p : 0 < V.live.card) :
    side R w ≤ side R V.live.card := by
  exact Nat.add_le_add_right (Nat.div_le_div_left x.down p) _

def reserve (t : Stage F) (n f w i : ℕ) :=
  8 * capital t n f * (radius t * radius t * side (radius t) w * i)

def credit (t : Stage F) (n f w i : ℕ) (V : t.Snapshot) (X : Selection t.pairs) :=
  stored t V X + reserve t n f w i

def divisor (t : Stage F) (n f : ℕ) := 16 * capital t n f

theorem positive (t : Stage F) (n f : ℕ) : 0 < divisor t n f :=
  Nat.mul_pos (by decide) (capital_pos _ _ _)

theorem credit_zero (e : Initial t V u n) (f : ℕ) :
    credit t n f V.live.card 0 V V.chosen = 0 := by
  simp [credit,stored,e.aligned,distance,reserve]

theorem due (g : 0 < w) (z : w/4 < i+1) (n f : ℕ) (t : Stage F) :
    2*capital t n f*(radius t*radius t*radius t) ≤ reserve t n f w (i+1) := by
  have m : radius t ≤ 4*(i+1)*side (radius t) w :=
    (side_span g).trans (Nat.mul_le_mul_right _ (by omega))
  calc
    _ = 2*capital t n f*(radius t*radius t)*radius t := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ m
    _ = _ := by unfold reserve;ring


end NR15.Ages
