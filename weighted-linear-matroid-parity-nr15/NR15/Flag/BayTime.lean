import NR15.Flag.PulseJourney
/-! A slot contributes a heavy stage and, precisely when the top
is strictly earlier than its bottom, one white stage. -/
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

def width (q : Slot x) : ℕ := if top q < bot q then 2 else 1
def time (p : Level.Sound n x) (q : Slot x) (k : ℕ) :=
  ∑ i ∈ range k, width (cell p q i)
def start (p : Level.Sound n x) (q : Slot x) := time p q (pos p q)
def finish (p : Level.Sound n x) (q : Slot x) := time p q (pos p q+1)

theorem time_next (p : Level.Sound n x) (q : Slot x) (k : ℕ) :
    time p q (k+1) = time p q k + width (cell p q k) := sum_range_succ _ _

theorem regular (p : Level.Sound n x) (q : Slot x) :
    Debt.Slots (time p q) (pos p q+1) := by
  constructor
  · simp [time]
  · intro j _
    rw [time_next,width]
    split <;> omega
  intro j _
  rw [time_next,width]
  split <;> omega

theorem under.index (u : under p q r) (v : k ≤ pos p r) :
    cell p q k = cell p r k := by
  have h := current (v.trans u.time)
  have w := current v
  exact h.1.equal_time (u.trans w.1) (h.2.trans w.2.symm)

theorem under.prefix_time (u : under p q r) (v : k ≤ pos p r+1) :
    Ridge.time p q k = Ridge.time p r k := by
  apply sum_congr rfl
  intro j m
  rw [u.index (show j ≤ pos p r by have := mem_range.mp m;omega)]

theorem local_span (p : Level.Sound n x) (q : Slot x) :
    finish p q = start p q + width q := by
  rw [start,finish,time_next,cell_here (under.self p q)]

theorem order (u : line p q r) : start p q = finish p r := by
  rw [start,finish,u.next,u.under.prefix_time le_rfl]

theorem start_at (u : k ≤ pos p q) :
    start p (cell p q k) = time p q k := by
  obtain ⟨l,g⟩ := current u
  rw [start,g,l.prefix_time (k:=k) (by omega)]

theorem finish_at (u : k ≤ pos p q) :
    finish p (cell p q k) = time p q (k+1) := by
  obtain ⟨l,g⟩ := current u
  rw [finish,g,l.prefix_time (k:=k+1) (by omega)]

include p₀ p₁
theorem Lift.same_width (v : Lift p₀ p₁ u σ q z) : Ridge.width q = Ridge.width z := by
  have := v.length p₀ p₁
  unfold Ridge.width
  split <;> split <;> omega

end NR15.Flag.Aux.Ridge

