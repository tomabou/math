import Rank2.OnlineFrame.Series
import Rank2.Forest.FrameBatch

/-! Padded rows are addressed by the two directions of an executable
equivalence. In particular, no search for a source row occurs. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

open Forest.Frame.Padding Numbered
variable {D N : Type} [DecidableEq D] {M : Bank A I J} {R : Input A I J}

@[macro_inline] def arrangeEC (E : I ⊕ D ≃ N) (e : ∀ i j, EC (M i j) c a)
    (h : 0 < c) (i : N) (j : J) : EC (arrange E M i j) c a := by
  unfold Padding.arrange
  cases E.symm i with
  | inl k => exact e k j
  | inr k => exact (EC.lit false h).mono le_rfl (by omega)

@[macro_inline] def leftEC (E : I ⊕ D ≃ N) (e : Inputs R c a)
    (h : 0 < c) (i j : N) : EC (left E R.left i j) c a := by
  unfold left
  cases E.symm i <;> cases E.symm j
  · exact e.left _ _
  · exact (EC.lit false h).mono le_rfl (by omega)
  · exact (EC.lit false h).mono le_rfl (by omega)
  · next p q => exact (EC.lit (decide (p = q)) h).mono le_rfl (by omega)

variable [Fintype N] [Fintype J] [Address N] [Address J] [Listing N] [Listing J]
    [Numbered N] [Numbered J] [Ranked N] [Ranked J] [Fintype T] [Address T] [Numbered T]
    [Ranked T] [DecidableEq J] [DecidableEq N] {u : Bank A N T} {v : Bank A T J} {f : ℕ}

@[macro_inline] def prepareEC (E : I ⊕ D ≃ N) (e : ∀ i j, EC (M i j) c a)
    (r : Inputs R c b) (hc : a+b+128 ≤ c) (hi : Listing.fee N ≤ 32)
    (hj : Listing.fee J ≤ 32) : EC (prepare E M R) c 101 :=
  .pair (materialize (arrangeEC E e (by omega)) (by omega) hi hj)
    (.pair (materialize (leftEC E r (by omega)) (by omega) hi hi)
      (materialize (arrangeEC E r.rows (by omega)) (by omega) hi hj))

@[macro_inline] def batchEC (E : I ⊕ D ≃ N)
    (e : ∀ i j, EC (M i j) c a) (r : Inputs R c b)
    (x : ∀ i j, EC (u i j) c f) (y : ∀ i j, EC (v i j) c f)
    (hc : a+b+3*f+1500 ≤ c) (hi : Listing.fee N ≤ 32) (hj : Listing.fee J ≤ 32)
    (h : 1024 ≤ c) (L : Labels I J) :
    FF' (batch E L M R u v) readNames (c+64) (size N+106) := by

  let v' := seriesEC x y (by omega) hi hj h (names E L)
  let prep := prepareEC E e r (by omega) hi hj
  exact (FF'.keep (prep.mono (Nat.le_add_right c 64) le_rfl) v').mono le_rfl (by omega)

end Rank2.OnlineFrame
