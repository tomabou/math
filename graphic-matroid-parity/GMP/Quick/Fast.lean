import GMP.Quick.Bound
import GMP.Panels.Thick.Near
import GMP.Queries.Tracks.Factory

/-! # A uniform near-regime tour reader -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}

open GMP.Panels.Thick
open GMP.Near.Geo
open GMP.Panels (Bit)
variable {d R : ℕ} {f : ℕ → ℕ} {buf : Sparse}

open GMP.Panels GMP.Queries

theorem exp_eq (n : ℕ) : exponent (Tracks.span n) = Time.width n/8+1 := by
  unfold exponent Tracks.span Bounds.bits
  omega

theorem poly_price (C n t Q : ℕ) :
    setupPrice C (Tracks.span n) t Q ≤
      (300000+C*2)*(Time.width n + 1)^2 * Thick.radix n * (t*Q+1) := by
  rw [setupPrice,exp_eq]
  change effort (32*Time.width n) t Q + 26 + 3*(Time.width n/8+1) +
    (t*Q+1)*(C*(Thick.radix n+1)+4) ≤ _
  have pos : 0 < Thick.radix n := by unfold Thick.radix; positivity
  generalize Thick.radix n = R at pos ⊢
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Nat.succ_eq_add_one u]
  unfold effort charge
  ring_nf
  omega

theorem fast : ∃ c C e, ∀ {n m k Q t : ℕ} {G : Instance (Fin n) (Fin m)}
    {rot : ℕ → ℕ} {onTree : ℕ → Bool} {r : Times} {D : Data},
    Budget.Shape n m k → Snapshot G Q (Tracks.span n) t rot onTree r D →
    (prepare.run D).1.1 = D ∧ ReadsRank (room n m) c (rank (prepare.run D).1) (r t) ∧
    (prepare.run D).2 ≤ C*(Time.width n + 1)^e * Thick.radix n * (t*Q+1) := by
  obtain ⟨c,read⟩ := rate
  obtain ⟨C,ins⟩ := inscribe
  refine ⟨c+11,300000+C*2,2,?_⟩
  intro n m k Q t G rot onTree r D sh snap
  have fit : room n m + 1 ≤ (2^exponent (Tracks.span n))^96 := by
    rw [exp_eq]
    refine le_trans ?_ (Digits.range_bound sh)
    unfold Navigation.span Tree.capacity room
    omega
  obtain ⟨base,yes,cost⟩ := bound ins read snap fit
  exact ⟨base,yes,cost.trans (poly_price _ _ _ _)⟩

end GMP.Tour.Quick
