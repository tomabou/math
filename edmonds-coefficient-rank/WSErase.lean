import WSCertJourney
import WSEraseScore

/-!
# One direct saturation program for all height bounds

The instrumented proof may vary the initial bounds and the very function
used to measure height. Its direct-field program stays identical, including
the probes, search order, and iteration count.
-/

set_option autoImplicit false
noncomputable section

namespace BoundedRank.WS
variable {F : Type} [Field F] {d : ℕ}

theorem erase_at (h h' : Height F) (s : Budget d) (n H H' Z Z' a a' : ℕ) :
    plain a (letI := h; certAt (F := F) (n := n) s H Z) =
    plain a' (letI := h'; certAt (F := F) (n := n) s H' Z') := by
  apply Erase.optCase
  · rfl
  · rfl
  · exact Erase.seq (Erase.seq rfl
      (erase_score h h' s n (probeHeight d n H Z) (probeHeight d n H' Z') a a')) rfl

theorem erase_improving (h h' : Height F) (s : Budget d) (n H H' Z Z' G G' a a' : ℕ) :
    plain a (letI := h; certImproving (F := F) (n := n) s H Z G) =
    plain a' (letI := h'; certImproving (F := F) (n := n) s H' Z' G') := by
  apply Erase.seq
  · exact Erase.two
      (Erase.seq rfl (erase_at h h' s n H H' Z Z' a a'))
      (Erase.seq rfl (erase_at h h' s n H H' (Z+G+1) (Z'+G'+1) a a'))
  · rfl

theorem erase_climb (h h' : Height F) (s : Budget d) (L n g H H' Z Z' G G' a a' : ℕ) :
    plain a (letI := h; certClimb (F := F) (n := n) (g := g) s L H Z G) =
    plain a' (letI := h'; certClimb (F := F) (n := n) (g := g) s L H' Z' G') := by
  apply Erase.optCase
  · apply erase_findSmall (X := Input d n g F × Point n F) (a := a) (a' := a')
    · rfl
    · exact Erase.seq rfl (erase_improving h h' s n H H' Z Z' G G' a a')
  · rfl
  · rfl

variable (F)

/-- Bit bounds are a statement about a single program, with no height input. -/
theorem erase_saturate (h h' : Height F) (s : Budget d) (L H H' G G' g n a a' : ℕ) :
    (letI := h; ((certSaturate (F := F) (g := g) (n := n) s L H G).lower (direct F a)).code) =
    (letI := h'; ((certSaturate (F := F) (g := g) (n := n) s L H' G').lower (direct F a')).code) := by
  apply Erase.loop
  · rfl
  · exact erase_climb h h' s L n g H H' (count s n * (G+1)) (count s n * (G'+1)) G G' a a'

end BoundedRank.WS
