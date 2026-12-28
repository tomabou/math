import GMP.Accounting

/-!
# From an input multigraph through preprocessing to the returned labels

A program consists of a test used in the greedy pass and an engine on the
densely numbered active graph. Correctness of those operations is separate
from their operation counts. The uniform bound in `correct_and_bound` is
conditional on the corresponding local work measurements.
-/

namespace GMP

open UMP

variable {n m c : ℕ} {C : ℝ} {G : Instance (Fin n) (Fin m)}

structure Program (G : Instance (Fin n) (Fin m)) where
  accept : Selection G.retained.card → Bool
  engine : Driver.Engine G.retained.card

namespace Program

variable (p : Program G)

/-- One scan in increasing reduced label order. -/
def seed := Driver.greedy p.accept (List.finRange G.retained.card) ∅

def report := Driver.run p.engine G.active.card p.seed

/-- Suppress a call to the reduced solver if there is no retained pair. -/
def answer : Selection m :=
  if 0 < G.retained.card then G.pack.lift p.report.answer else ∅

/-- The actual routines are required only on a nonempty reduced instance. -/
structure Valid : Prop where
  accept : 0 < G.retained.card → ∀ s, p.accept s = true ↔ Independent G.pack.reduced.matrix s
  engine : 0 < G.retained.card → Driver.Contract G.pack.reduced.matrix
    (Policy.K G.active.card) (Policy.cap G.active.card) p.engine

variable {p}

theorem Valid.replay (h : p.Valid) (hb : 0 < G.retained.card) :
    Driver.Replay G.pack.reduced.matrix (Policy.K G.active.card) (Policy.cap G.active.card)
      p.seed p.report :=
  Driver.run_spec (h.engine hb) (Driver.greedy_start (h.accept hb))

theorem Valid.maximum (h : p.Valid) : G.Maximum p.answer := by
  rw [answer]
  split
  · next hb =>
    exact (G.pack.maximum_iff _).mp
      ((G.pack.reduced.maximum_iff_optimal _).mpr (h.replay hb).optimal)
  · next hb => exact G.empty_maximum (Nat.eq_zero_of_not_pos hb)

/-- One setup measurement and the per-entry measurements of this report.
The startup budget includes orientation, sorting, removal of isolated
vertices, dense numbering, the greedy pass and lifting the answer. -/
structure Measurements (h : p.Valid) (c : ℕ) (C : ℝ) where
  setup : ℕ
  setup_bound : (setup : ℝ) ≤ C * ((n : ℝ) + m * Time.W n)
  calls : ∀ hb : 0 < G.retained.card,
    Driver.LocalWork (h.replay hb).trace G.retained.card c C

namespace Measurements

variable {h : p.Valid} (w : Measurements h c C)

def reducedSteps : ℕ :=
  if hb : 0 < G.retained.card then
    (∑ ℓ ∈ Finset.Icc 1 G.active.card, (w.calls hb).sumAt ℓ) + (w.calls hb).finalCheck
  else 0

def elapsed := w.setup + w.reducedSteps

/-- Realize the cost interface with the actual active dimensions, without
assuming the size reduction or the two deficit inequalities. -/
def account : Time.Account n m c C where
  setup := w.setup
  work := w.reducedSteps
  setup_bound := w.setup_bound
  reduction := by
    by_cases hb : 0 < G.retained.card
    · right
      have ha := G.active_pos hb
      refine ⟨G.active.card, G.retained.card, ha, G.active_le, G.retained_le,
        G.active_le_four, G.retained_le_fourth, (h.replay hb).trace,
        (h.replay hb).contracts ha (w.calls hb), ?_⟩
      rw [reducedSteps, dite_eq_left hb]
      exact le_rfl
    · exact Or.inl (by rw [reducedSteps, dite_eq_right hb])

theorem elapsed_eq : w.elapsed = w.account.elapsed := rfl

end Measurements

/-- Uniform in the original graph and its table history. No local cost
bounds for a particular implementation are asserted by this theorem. -/
theorem correct_and_bound (c : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n m : ℕ} {G : Instance (Fin n) (Fin m)} {C : ℝ}
      {p : Program G} (h : p.Valid) (w : Measurements h c C), 0 < n → 0 ≤ C →
      G.Maximum p.answer ∧ (w.elapsed : ℝ) ≤ D * C * Time.target n m := by
  obtain ⟨D, hd, ht⟩ := Time.u3 c
  refine ⟨D, hd, ?_⟩
  intro n m G C p h w hn hc
  exact ⟨h.maximum, ht w.account hc hn⟩

/-- Concrete serial backend for testing the correctness side of the interface. -/
def serial (G : Instance (Fin n) (Fin m)) (next : Driver.Serial.Next G.retained.card) :
    Program G where
  accept := Driver.Serial.test G.pack.reduced.matrix
  engine := Driver.Serial.engine next (Policy.cap G.active.card)

theorem serial_valid {next : Driver.Serial.Next G.retained.card}
    (h : Driver.Serial.Exact G.pack.reduced.matrix next) : (serial G next).Valid :=
  ⟨fun _ => Driver.Serial.test_iff _, fun _ =>
    Driver.Serial.contract h _ _ (Policy.cap_pos G.active.card)⟩

end Program
end GMP
