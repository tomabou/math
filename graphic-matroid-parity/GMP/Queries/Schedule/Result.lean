import GMP.Queries.Schedule.Bottom

/-!
# Uniform programs for one and two sequences of graph levels

The existential program is chosen before the graph, the horizon,
the width or the protocol is given. The proof uses 4096 as the
fixed denominator of the stride.
-/

namespace GMP.Queries.Schedule

open Levels Channels
open Epoch (Protocol Program)
open Anchor (Item)

def width (z w : ℕ) := bitCount z 8192 w
def pools (z m : ℕ) := slots (digits z) m 8192
def budget (s : Frame) (v : Kind) (z m : ℕ) := pools z m+s.fixed v

structure Fits (s : Frame) (L m w z : ℕ) : Prop where
  major : Major s (magnitude w z)
  length : 0 < s.length
  top : s.top ≤ w
  step : s.step = stride w
  slots : m ≤ magnitude w z
  tokens : L ≤ magnitude w z

variable {R V Z : Type} {v : Kind} {b e k z m L w : ℕ} {s : Frame}

theorem Fits.high (x : Fits s L m w z) : s.top ≤ s.step*4096 := by
  rw [x.step]
  exact x.top.trans (covers w)

theorem Fits.params (x : Fits s L m w z) :
    Parameters s L (width z w) (pools z m) (digits z) :=
  parameters x.major x.length x.step x.slots x.tokens 8192

theorem fixed_size (z m : ℕ) : slots (digits z) m 4096 ≤ pools z m := by
  change _ ≤ slots (digits z) m (4096+4096)
  rw [slots_add]
  exact slots_ge _ _ _

def Runs (f : Program (Item R) Z) (p : Protocol V (Item R) Z) (s : Frame) (v : Kind)
    (m w z : ℕ) :=
  Built f p s m (width z w) (budget s v z m) s.T

theorem build_one (r : Routines R Z v.d b) (kind : v = .short ∨ v = .pair) (z k : ℕ) :
    ∃ f : Program (Item R) Z, ∀ {V : Type} {q : Picture R V v} {p : Protocol V (Item R) Z}
        {s L m w}, s.k = k → Fits s L m w z →
        CheckedAt r q p s L (width z w) → Uniform r p (width z w) →
        Runs f p s v m w z := by
  obtain ⟨_,price⟩ := exists_rate r.scalar (digits z) v.d b
  obtain ⟨_,leaf⟩ := end_rate r.scalar v.d b
  refine ⟨(family (v := v) r price k).stack (bottom r leaf).program 4096,?_⟩
  intro V q p s L m w arity fit checked all
  subst k
  have low : v ≠ .upper := by rcases kind with rfl|rfl <;> decide
  exact single kind fit.high (checked.family fit.params price 4096)
    (checked.last fit.params low all leaf) (fixed_size z m)
    (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem build_two (upper : Routines R Z Kind.upper.d b) (lower : Routines R Z Kind.lower.d e)
    (z k : ℕ) :
    ∃ f : Program (Item R) Z, ∀ {V : Type} {q : Picture R V .upper} {y : Picture R V .lower}
        {p : Protocol V (Item R) Z} {s L m w}, s.k = k → Fits s L m w z →
        CheckedAt upper q p s L (width z w) → CheckedAt lower y p s L (width z w) →
        Uniform lower p (width z w) → Runs f p s .upper m w z := by
  obtain ⟨_,hi⟩ := exists_rate upper.scalar (digits z) Kind.upper.d b
  obtain ⟨_,lo⟩ := exists_rate lower.scalar (digits z) Kind.lower.d e
  obtain ⟨_,leaf⟩ := end_rate lower.scalar Kind.lower.d e
  let l := family (v := .lower) lower lo k
  let t := family (v := .upper) upper hi k
  refine ⟨t.stack (l.stack (bottom lower leaf).program 4096) 4096,?_⟩
  intro V q y p s L m w arity fit hq hy all
  subst k
  exact double fit.high (hq.family fit.params hi 4096) (hy.family fit.params lo 4096)
    (hy.last fit.params (by decide) all leaf) (show slots (digits z) m (4096+4096) ≤ pools z m from le_rfl)
    (Nat.le_add_right _ _) (Nat.le_add_left _ _)

end GMP.Queries.Schedule
