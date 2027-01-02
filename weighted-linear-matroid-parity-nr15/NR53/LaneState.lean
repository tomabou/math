import NR53.LadderSeedState
import NR53.Cabinet

/-! Read just the scalar data needed by the next scan. The old stage identifiers are the normalized pins on wide parts and the original input hubs elsewhere. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Reserve Nested
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {x : I → X} {n m : ℕ} {j : X → ℕ}
  {a b : X → Mem ℕ} {r₀ : X → Mem ℤ} {p₀ : X → Mem (Pile F)}
  {c : X → Reserve.Config F} {d : X → Data F} {h : X → ℕ}

def stageKey (c : Reserve.Config F) (j : ℕ) := pinAt c.1.1 c.1 j

def releasedCoeff (c : Reserve.Config F) (p : Mem (Pile F)) (t i : ℕ) : F :=
  if wideAt c.1 i then 0 else if rateAt c.1 i = 0 then 0 else
    if decide (0 < (p i).1) && decide ((p i).1 = t) then (Pile.top (p i)).2.2.1 else 0

def shiftCell (c : Reserve.Config F) (price : Mem ℤ) (p : Mem (Pile F)) (t i : ℕ) :=
  let j := stageKey c i
  (j,if price j = price i then releasedCoeff c p t i else 0)

def materialShifts (c : Reserve.Config F) (price : Mem ℤ) (p : Mem (Pile F)) (t : ℕ) :=
  tab (0,0) c.2.2.1 (shiftCell c price p t)

def boosted (c : Reserve.Config F) (d : Data F) (base : Mem ℕ) (i : ℕ) :=
  if oldAt c.1 i && decide (d.2.1 i = i) then c.2.2.1+base i else base i

def priorityAt (c : Reserve.Config F) (d : Data F) (base : Mem ℕ) :=
  tab 0 c.2.2.1 (boosted c d base)

def tally (n : ℕ) (p : Mem ℕ) := (Seats.counts p n).1

def lightFlags (c : Reserve.Config F) (d : Data F) :=
  let n := c.2.2.1
  let keys := tab 0 n (stageKey c)
  let parent := tally n keys
  let child := tally n d.2.1
  tab false n fun i => !wideAt c.1 i && !(decide (parent (keys i) < 2 * child (d.2.1 i)))

abbrev LaneInput (F : Type) :=
  Reserve.Config F × Data F × Mem ℕ × Mem ℤ × Mem (Pile F) × ℕ
abbrev Instructions (F : Type) := Mem ℕ × Mem Bool × Shifts F

def instructions (a : LaneInput F) : Instructions F :=
  (priorityAt a.1 a.2.1 a.2.2.1,lightFlags a.1 a.2.1,
    materialShifts a.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2)

theorem fixed_stageKey (u : Fixed F c) (v : Fixed F j) :
    Fixed F (fun x => stageKey (c x) (j x)) :=
  (wide_at_cost u.fst v).branch (mark_cost u.fst v) (u.fst.fst.snd.fst.get v)

theorem fixed_releasedCoeff (u : Fixed F c) (g : Fixed F p₀) (l : Fixed F h) (v : Fixed F j) :
    Fixed F (fun x => releasedCoeff (c x) (p₀ x) (h x) (j x)) := by
  have e := rate_cost u.fst v
  have t := (g.get v).fst
  have y := (((Fixed.num 0).lt t).both (t.eq l)).branch
    (top_cost (g.get v)).snd.snd.fst (.lit 0)
  exact (wide_at_cost u.fst v).branch (Fixed.lit 0)
    (.by_test (e.sameInt (.int 0)) (.lit 0) y)

theorem fixed_shiftCell (u : Fixed F c) (r : Fixed F r₀) (g : Fixed F p₀)
    (l : Fixed F h) (v : Fixed F j) :
    Fixed F (fun x => shiftCell (c x) (r₀ x) (p₀ x) (h x) (j x)) := by
  have b := fixed_stageKey u v
  have y := r.get b
  have t := r.get v
  exact b.pair (.by_test (y.sameInt t) (fixed_releasedCoeff u g l v) (.lit 0))

end NR53.Front
