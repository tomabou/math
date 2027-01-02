import NR15.Tier.PrimeScaled
import NR15.Flag.ArbitrarySource
/-! The last ordinary regime is an actual numerical subroutine.
Its only visible parameters are the digit packet, bare frame and radius. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Late
open NR53 NR53.Phase NR53.Branched NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Tier.Study Finset NR53.Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {σ : ℝ} {k d : ℕ}

open NR15.Flag
variable {δ ε : ℝ} {h b n C e : ℕ}

open NR53.Phys.Uncut
variable {X : Stage F → Digit.Frame F} {B E : Stage F → ℕ}

theorem paid_tail (d : 0 < δ) (s : 3/2 < σ) (y : 3/2+δ+ε ≤ σ)
    (l : ∀ t, (↑(E t+2:ℕ):ℝ) ≤ ↑C*(major (radius t):ℝ)^ε)
    (z : ∀ t, Station.Starts t (X t) (radius t) (span t) (B t))
    (p : ∀ t, B t*B t ≤ radius t*E t) (w : 7 ≤ k) {m : ℕ} (r : 1 ≤ m) :
    Paced F (fun t => Station.source t (X t) (radius t))
      (fun t => Digit.bare (Station.close d t (X t) (radius t)))
      (fun t => t.bill σ k) (fun t => t.limit m) := by
  obtain ⟨j⟩ := issuer F
  obtain ⟨engine⟩ := Timeline.Track.Wide.numerical j d
  have h := Station.paid_close (T:=id) (X:=X) (H:=radius) (N:=span) (B:=B) (E:=E) engine d z p
  exact higher_reserve (h.grow (multiple σ C)
    (fun t => cost (z t).shape s.le y w (l t))) 72001 (fun t => scaled_lag t r)

structure Entry (F : Type) [Field F] [DecidableEq F] (σ ε : ℝ) where
  degree : ℕ
  delay : ℕ
  last : Stage F → Digit.Frame F
  cutoff : Stage F → ℕ
  excess : Stage F → ℕ
  scale : ℕ
  starts : ∀ t, Station.Starts t (last t) (radius t) (span t) (cutoff t)
  excess_bound : ∀ t, cutoff t*cutoff t ≤ radius t*excess t
  size : ∀ t, (↑(excess t+2:ℕ):ℝ) ≤ ↑scale*(major (radius t):ℝ)^ε
  paid : Paced F Stage.input (fun t => Digit.bare (last t))
    (fun t => t.bill σ degree) (fun t => t.limit delay)

namespace Entry
variable (u : Entry F σ ε)

theorem supply (s : 3/2 < σ) :
    Paced F Stage.input (fun t => Station.source t (u.last t) (radius t))
      (fun t => t.bill σ (u.degree+7)) (fun t => t.limit (u.delay+1)) := by
  have p := (u.paid.mono (U:=fun t => t.bill σ (u.degree+7))
    (fun t => rate_mono t.pos le_rfl (Nat.le_add_right ..))).cap
    (P:=fun t => t.limit (u.delay+1)) (fun t =>
      Nat.pow_le_pow_right (logFactor_pos _) (Nat.le_succ _))
  exact (((Stage.pay_task (by linarith) _).paced _).pair p).pair
    ((paid_radius s.le (by omega)).paced _)

def arrival (d : 0 < δ) (s : 3/2 < σ) (y : 3/2+δ+ε ≤ σ) : Close.Arrival F σ where
  degree := u.degree+7
  delay := u.delay+1
  last t := Station.close d t (u.last t) (radius t)
  state t := ((u.starts t).finished d).1.toState
  empty t := ((u.starts t).finished d).2.1
  paid := (u.supply s).seq (paid_tail d s y u.size u.starts u.excess_bound
    (Nat.le_add_left ..) (Nat.succ_pos _))

include u in
theorem available (s : 3/2 < σ) (y : 3/2+ε < σ) :
    ∃ p : Passes F σ, Nonempty (Tier.Study.Record p) :=
  (u.arrival (show 0 < σ - (3/2+ε) by linarith) s (by linarith)).available s

end Entry
end NR15.Digit.Late
