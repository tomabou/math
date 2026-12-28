import GMP.PolicyProof

/-!
# From the executable driver to the cost ledger

Tables at each odd length are recovered from the actual driver log. A
terminal gain is recorded as one entry at its actual distance. Empty and
skipped lengths receive empty lists. The deficit is *defined* by the future
successes in the log, and both accounting axioms of `GMP.Time.Trace` are
proved for these lists.
-/

namespace GMP.Driver

open UMP Restart

variable {F : Type} [Field F] {n m k ℓ : ℕ} {A : PairMatrix F n m}
variable {s t u : Selection m} {xs : List (List Entry)} {ys : List (Selection m)}
variable {K cap : ℕ → ℕ}

namespace Log

abbrev Event := ℕ × List Entry

def entries : List Event → ℕ → List Entry
  | [], _ => []
  | (d, x) :: es, ℓ => if d = ℓ then x ++ entries es ℓ else entries es ℓ

def remaining : List Event → ℕ → ℕ
  | [], _ => 0
  | (d, x) :: es, ℓ => if ℓ ≤ d then total x + remaining es ℓ else remaining es ℓ

theorem total_append (a b : List Entry) : total (a ++ b) = total a + total b := by
  induction a with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append, total, ih, Nat.add_assoc]

theorem spent (es : List Event) (ℓ : ℕ) :
    total (entries es ℓ) + remaining es (ℓ+1) = remaining es ℓ := by
  induction es with
  | nil => rfl
  | cons x es ih =>
    rcases x with ⟨d, x⟩
    simp only [entries, remaining]
    split_ifs <;> (try rw [total_append]) <;> omega

/-- The entries after the square-root threshold have one successful gain each. -/
def terminal (s : Selection m) : List (Selection m) → List Event
  | [] => []
  | t :: ts => (distance s t, [⟨1, true⟩]) :: terminal t ts

def phases : ℕ → List (List Entry) → List Event → List Event
  | _, [], tail => tail
  | k, x :: xs, tail => (dist k, x) :: phases (k+1) xs tail

theorem terminal_le (h : Route A s ys t) (ℓ : ℕ) :
    remaining (terminal s ys) ℓ ≤ t.card - s.card := by
  induction h with
  | halt => exact Nat.zero_le _
  | advance _ hg hr ih =>
    have := hr.length
    have := hg.1.2
    simp only [terminal, remaining, total]
    split <;> omega

theorem terminal_bound (h : Route A s ys t) (ℓ : ℕ) :
    remaining (terminal s ys) ℓ * ℓ ≤ n := by
  induction h with
  | halt => simp [terminal, remaining]
  | @advance s t u ys hs hg rest ih =>
    by_cases hle : ℓ ≤ distance s t
    · have hcnt := terminal_le (Route.advance hs hg rest) ℓ
      exact (Nat.mul_le_mul hcnt (hle.trans (Nat.le_succ _))).trans (gap hs hg rest.optimal)
    · simpa only [terminal, remaining, ite_eq_right hle] using ih

theorem phases_le (h : Layers A K cap k s xs t) (hr : Route A t ys u) (ℓ : ℕ) :
    remaining (phases k xs (terminal t ys)) ℓ ≤ u.card - s.card := by
  induction h with
  | nil => exact terminal_le hr _
  | @cons k s t w x xs hs step tail ih =>
    have ht := ih hr
    have hc := step.move.count
    have hm := tail.count
    have hu := hr.length
    simp only [phases, remaining]
    split <;> omega

theorem phases_bound (h : Layers A K cap k s xs t) (hr : Route A t ys u) (ℓ : ℕ) :
    remaining (phases k xs (terminal t ys)) ℓ * ℓ ≤ n := by
  induction h with
  | nil => exact terminal_bound hr _
  | @cons k s t w x xs hs step tail ih =>
    by_cases hle : ℓ ≤ dist k
    · have hcnt := phases_le (Layers.cons hs step tail) hr ℓ
      exact (Nat.mul_le_mul hcnt (hle.trans (Nat.le_succ _))).trans (hs.gap hr.optimal.1)
    · simpa only [phases, remaining, ite_eq_right hle] using ih hr

theorem terminal_empty (h : Route A s ys t) (hs : Lower A s k) (hℓ : ℓ < k) :
    entries (terminal s ys) ℓ = [] := by
  induction h with
  | halt => rfl
  | @advance s t u ys hi hg rest ih =>
    have hle := hs.length t hg.1
    have ht : Lower A t k :=
      ⟨hg.1.1, fun _ hu => hle.trans (UMP.nondecreasing hi hg hu)⟩
    rw [terminal, entries, ite_eq_right (by omega), ih ht]

theorem phases_empty (h : Layers A K cap k s xs t) (hr : Route A t ys u) (hℓ : ℓ < dist k) :
    entries (phases k xs (terminal t ys)) ℓ = [] := by
  induction h with
  | nil hs => exact terminal_empty hr hs hℓ
  | cons _ _ _ ih =>
    rw [phases, entries, ite_eq_right (ne_of_gt hℓ)]
    exact ih hr (by unfold dist at *; omega)

/-- All of the layer records at a short distance come from one layer.
The schedule cannot accidentally include a successful terminal search. -/
theorem phases_schedule (h : Layers A (K ∘ dist) (cap ∘ dist) k s xs t)
    (hr : Route A t ys u) (hℓ : ℓ < dist (k + xs.length)) :
    Schedule (K ℓ) (cap ℓ) (entries (phases k xs (terminal t ys)) ℓ) := by
  induction h with
  | nil hs =>
    rw [phases, terminal_empty hr hs hℓ]
    exact .nil
  | @cons k s t w x xs hs step tail ih =>
    rw [phases, entries]
    by_cases he : dist k = ℓ
    · rw [ite_eq_left he, phases_empty tail hr (by unfold dist at *; omega),
        List.append_nil, ← he]
      exact step.schedule
    · rw [ite_eq_right he]
      rw [List.length_cons, show k + (xs.length + 1) = k+1+xs.length by omega] at hℓ
      exact ih hr hℓ

theorem terminal_single (s : Selection m) (ys : List (Selection m)) (ℓ : ℕ) :
    (entries (terminal s ys) ℓ).length = total (entries (terminal s ys) ℓ) := by
  induction ys generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [terminal, entries]
    split <;> simp [total, ih t, Nat.add_comm]

theorem after_layers (h : dist k + 2 * xs.length ≤ ℓ + 1) (tail : List Event) :
    entries (phases k xs tail) ℓ = entries tail ℓ := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at h
    rw [phases, entries, ite_eq_right (by omega)]
    exact ih (by unfold dist at *; omega)

end Log

def Report.events (z : Report m) : List Log.Event :=
  Log.phases 1 z.tables (Log.terminal z.boundary z.singles)

variable {z : Report m}

def Replay.trace (h : Replay A K cap s z) : Time.Trace n where
  tables := Log.entries z.events
  gap := Log.remaining z.events
  spent ℓ _ := (Log.spent _ ℓ).le
  distance ℓ _ := Log.phases_bound h.layers h.terminal ℓ

theorem Replay.spent_eq (h : Replay A K cap s z) (ℓ : ℕ) :
    total (h.trace.tables ℓ) + h.trace.gap (ℓ+1) = h.trace.gap ℓ :=
  Log.spent z.events ℓ

theorem Replay.schedule (h : Replay A (K ∘ dist) (cap ∘ dist) s z)
    (hℓ : (ℓ : ℝ) ≤ Real.sqrt n) :
    Schedule (K ℓ) (cap ℓ) (h.trace.tables ℓ) := by
  have hsq := (Real.le_sqrt (Nat.cast_nonneg ℓ) (Nat.cast_nonneg n)).mp hℓ
  have hle : ℓ ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by exact_mod_cast hsq)
  exact Log.phases_schedule h.layers h.terminal (by
    rw [h.number]
    exact hle.trans_lt (cutoff n))

theorem Replay.long_single (h : Replay A K cap s z)
    (hl : Real.sqrt n < (ℓ : ℝ)) :
    (h.trace.tables ℓ).length = h.trace.wins ℓ := by
  have hlt : Nat.sqrt n < ℓ := by
    by_contra hn
    have hsq := Nat.le_sqrt'.mp (le_of_not_gt hn)
    exact hl.not_ge (Real.le_sqrt_of_sq_le (by exact_mod_cast hsq))
  change (Log.entries z.events ℓ).length = total (Log.entries z.events ℓ)
  rw [Report.events]
  by_cases hn : n = 0
  · have he : z.tables = [] := List.length_eq_zero_iff.mp (h.number.trans (by rw [hn]; rfl))
    rw [he, Log.phases, Log.terminal_single]
  · have hpos : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
    have he : dist 1 + 2 * z.tables.length ≤ ℓ + 1 := by
      rw [h.number]
      unfold dist layerCount
      omega
    rw [Log.after_layers he, Log.terminal_single]

end GMP.Driver

namespace GMP.Driver

open UMP Restart

variable {F : Type} [Field F] {n m k ℓ : ℕ} {A : PairMatrix F n m}
variable {s t : Selection m} {xs : List (List Entry)} {ys : List (Selection m)}
variable {K cap : ℕ → ℕ} {z : Report m}

theorem Log.terminal_range (h : Route A s ys t) (hout : n < ℓ) :
    entries (terminal s ys) ℓ = [] := by
  induction h with
  | halt => rfl
  | advance hs hg _ ih =>
    have := hg.1.le_rank hs
    rw [terminal, entries, ite_eq_right (by omega), ih]

/-- The finite accounting interval includes every actual entry. -/
theorem Replay.outside (h : Replay A K cap s z) (hout : ℓ ∉ Finset.Icc 1 n) :
    h.trace.tables ℓ = [] := by
  change Log.entries z.events ℓ = []
  rw [Report.events]
  by_cases he : ℓ = 0
  · subst ℓ
    exact Log.phases_empty h.layers h.terminal (by decide)
  · have hn : n < ℓ := by simp only [Finset.mem_Icc] at hout; omega
    by_cases hz : n = 0
    · have hxs : z.tables = [] := List.length_eq_zero_iff.mp
        (h.number.trans (by rw [hz]; rfl))
      rw [hxs, Log.phases]
      exact Log.terminal_range h.terminal hn
    · have hs : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
      have hp : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
      have hw : dist 1 + 2 * z.tables.length ≤ ℓ + 1 := by
        rw [h.number]
        unfold dist layerCount
        omega
      rw [Log.after_layers hw]
      exact Log.terminal_range h.terminal hn

end GMP.Driver
