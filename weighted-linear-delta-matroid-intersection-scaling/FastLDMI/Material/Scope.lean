import FastLDMI.Material.Lower

/-!
# Geometric constraints on a stream

General updates can always use an empty zone. They are charged by
their number independently of the ordinary interval overlap.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

def Gate.Valid (g : Gate K n) : Prop :=
  (∀ i j k, i ≤ j → j ≤ k → g.zone i → g.zone k → g.zone j) ∧
  (g.broad = false → ∀ i, g.row i ≠ 0 → g.zone i)

def flagged (b : Bool) := if b then 1 else (0:ℕ)
def exceptions (xs : List (Event K n)) := mass xs (fun g => flagged g.broad)
def touches (xs : List (Event K n)) (i : Fin n) := mass xs (fun g => flagged (g.zone i))
def Bounded (xs : List (Event K n)) (H : ℕ) :=
  (∀ g ∈ events xs, g.Valid) ∧ ∀ i, touches xs i ≤ H

variable {xs ys : List (Event K n)}

omit [Field K] in
theorem events_append (xs ys : List (Event K n)) :
    events (xs++ys) = events xs ++ events ys := by simp [events]

omit [Field K] in
theorem taps_append (xs ys : List (Event K n)) :
    taps (xs++ys) = taps xs + taps ys := by simp [taps,events_append]

omit [Field K] in
theorem mass_append (xs ys : List (Event K n)) (f : Gate K n → ℕ) :
    mass (xs++ys) f = mass xs f + mass ys f := by simp [mass,events_append]

omit [Field K] in
theorem except_append (xs ys : List (Event K n)) :
    exceptions (xs++ys) = exceptions xs + exceptions ys := mass_append .. 

omit [Field K] in
theorem touch_append (xs ys : List (Event K n)) (i : Fin n) :
    touches (xs++ys) i = touches xs i + touches ys i := mass_append .. 

theorem passed (D : Flags k) : (mask D).card = ∑ i, flagged (D i) := by
  simp [mask,flagged,sum_boole]

theorem exception_eq (xs : List (Event K n)) :
    (collect xs).tape.scheme.exceptions = exceptions xs := by
  rw [Scheme.exceptions,passed]
  exact mass_eq xs (fun g => flagged g.broad)

theorem Bounded.good (b : Bounded xs H) : (collect xs).tape.scheme.Good H := by
  have ok (i : Fin (collect xs).body.length) : ((collect xs).body.get i).gate.Valid :=
    b.1 _ (by rw [← events_eq]; exact List.mem_map_of_mem (List.get_mem ..))
  constructor
  · exact fun i => (ok i).1
  · intro j
    rw [passed]
    exact (mass_eq xs (fun g => flagged (g.zone j))).le.trans (b.2 j)
  · intro i j x
    change (if ((collect xs).body.get i).gate.broad then 0 else
      - ((collect xs).body.get i).gate.row j) ≠ 0 at x
    split at x
    · exact (x rfl).elim
    rename_i h
    exact (ok i).2 (by simpa using h) j (neg_ne_zero.mp x)

theorem Bounded.append_zero (x : Bounded xs H) (y : Bounded ys 0) : Bounded (xs++ys) H := by
  constructor
  · intro g h
    rw [events_append,List.mem_append] at h
    exact h.elim (x.1 _) (y.1 _)
  · intro i
    rw [touch_append,le_zero_iff.mp (y.2 _),add_zero]; exact x.2 i

end
end FastLDMI.Material
