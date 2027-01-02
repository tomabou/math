import NR15.Flag.BayTime
/-! The valuation reads a stream only at valid local times. A
path is therefore independent of arbitrary padding. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Flag.Aux.Pulse
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

def clock (p : Level.Sound n x) (q : Slot x) (d : ℕ) :=
  #((range (pos p q+1)).filter fun i => time p q (i+1) ≤ d)

theorem clock_eq (h : k ≤ pos p q) (a : time p q k ≤ d) (b : d < time p q (k+1)) :
    clock p q d = k := by
  have w := regular p q
  have e : ((range (pos p q+1)).filter fun i => time p q (i+1) ≤ d) = range k := by
    ext j
    rw [mem_filter,mem_range,mem_range]
    constructor
    · rintro ⟨l,v⟩
      by_contra! y
      exact b.not_ge ((w.mono (Nat.succ_le_succ y) l).trans v)
    intro l
    exact ⟨by omega,(w.mono l (by omega)).trans a⟩
  rw [clock,e,card_range]

theorem time_locate (a : d < time p q k) :
    ∃ i, i < k ∧ time p q i ≤ d ∧ d < time p q (i+1) := by
  induction k with
  | zero =>
    rw [(regular p q).start] at a
    omega
  | succ k ih =>
    by_cases h : d < time p q k
    · obtain ⟨i,r,e⟩ := ih h
      exact ⟨i,Nat.lt_succ_of_lt r,e⟩
    exact ⟨k,Nat.lt_succ_self _,le_of_not_gt h,a⟩

abbrev Logbook (x : Cabinet F) := Slot x → Mem (Pulse.Event F)

def stream (p : Level.Sound n x) (V : Logbook x) (q : Slot x) (d : ℕ) :=
  let r := cell p q (clock p q d)
  V r (d - start p r)

theorem stamp_at (V : Logbook x) (b : under p q r) (h : d < width r) :
    stream p V q (start p r+d) = V r d := by
  have e : time p q (pos p r) = start p r := b.prefix_time (Nat.le_succ _)
  have f : time p q (pos p r+1) = start p r + width r :=
    (b.prefix_time le_rfl).trans (local_span p r)
  rw [stream,clock_eq b.time (by omega) (by omega),cell_here b]
  simp

theorem entry_at (V : Logbook x) (b : k ≤ pos p q)
    (h : time p q k ≤ d) (l : d < time p q (k+1)) :
    stream p V q d = V (cell p q k) (d-time p q k) := by
  simp only [stream,clock_eq b h l,start_at b]

def meter (p : Level.Sound n x) (V : Logbook x) : Meter p :=
  ⟨time p,fun q => Pulse.rule (stream p V q),regular p⟩

end NR15.Flag.Aux.Ridge

