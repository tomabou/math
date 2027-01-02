import NR15.Flag.LaneVisible

/-! A mark walk may be chosen separately at each retirement. Only
the interior slots are required to have a witness in both directions.
The executable event tables contain none of these walks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lane
open NR53 NR15.Run Roster Finset
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t a b L : ℕ}

open Assembly
variable {D : Type*} {S : Finset D} {x : Tray F}

structure Route (x : Tray F) (S : Finset D) where
  len : D → ℕ
  first : D → ℕ
  last : D → ℕ
  slot : D → ℕ → ℕ
  use : D → ℕ → ℕ
  unit : 0 < level x
  scale : mode x ≠ 0 → level x = 1
  cover : ∀ t < Lane.len x, ∃ d ∈ S, t = first d ∨ t = last d ∨ ∃ j < len d, slot d j = t
  valid : ∀ d ∈ S, ∀ j < len d, slot d j < Lane.len x
  path : ∀ i < Lane.rows x, ∀ d ∈ S, ∃ w : ℕ → Marks.Spot,
    ∀ j < len d, Visible (stage x (slot d j)).1 (arm x (slot d j) i)
      (w j) (w (j+1)) (use d j)

namespace Route
variable (c : Route x S)
include c

def record : Record (problem x) S where
  len := c.len
  first := c.first
  last := c.last
  slot := c.slot
  use := c.use
  every _ _ t u _ := c.cover t u
  crossed i u d v := by
    obtain ⟨w,h⟩ := c.path i u d v
    by_cases g : mode x = 0
    · apply Marks.ordinal (w:=w)
      intro j p
      apply (h j p).ord (t:=c.slot d j) c.unit
      rw [touched,event_eq u (c.valid _ v _ p),hit,g]
      exact id
    rw [show Assembly.level (problem x) = 1 from c.scale g]
    apply Marks.grades (w:=w)
    intro j p
    apply (h j p).fee (t:=c.slot d j) (L:=level x) g
    rw [touched,event_eq u (c.valid _ v _ p)]
    exact id

end Route
end NR15.Flag.Lane
