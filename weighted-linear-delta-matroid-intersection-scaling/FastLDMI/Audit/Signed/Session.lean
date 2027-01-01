import FastLDMI.Audit.Signed.Cuts
import FastLDMI.Audit.Signed.Motion

/-!
# Price bounds before and after projection

The array materialized by the blocker includes the slots of *unused*
auxiliary pairs. The abstract dual conditions impose no price bounds
on these slots. We recover their actual values from the clocked search
and hence bound the entire physical array.
-/
open LDMI Finset
namespace FastLDMI.Audit.Signed
open HI HI.Frozen

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {F : Frozen T I R K} {d : ℕ} {M : Mat (Axes T I) K}
    {B : Board T I R K} {S : Session T I R K} {z : Schedule T I R}

omit [Fintype I] [Fintype R] in
theorem board_price (u : HI.Forest B d) (x : V T I R) :
    -(d:ℤ) ≤ B.base d x ∧ B.base d x ≤ (d:ℤ)+1 := by
  unfold Board.base
  split
  next m =>
    have h := u.capped m
    omega
  split
  next m =>
    have h := (u.outer x m).early
    omega
  omega

theorem stored_price (u : Good z M S) (e : Paid S) (x : V T I R) :
    -(S.round:ℤ) ≤ S.freeze.p x ∧ S.freeze.p x ≤ 2*(S.round:ℤ)+1 := by
  have m := prepared_mass (u.prepared e) x
  have b := board_price u.trees.toForest x
  have l := S.level x
  unfold Frozen.level Frozen.time at l
  omega

theorem shell_prices [DecidableEq K] {w : Victory T I}
    (room : 2 * Fintype.card I < Fintype.card R) (a : Alt M)
    (r : z.shortest M = some (w,F)) :
    w.distance ≤ Fintype.card I ∧ F.Valid M w.distance ∧
      Box F.p (2*(w.distance:ℤ)+1) := by
  have h := z.captured room a
  rw [Schedule.shortest] at r
  cases e : z.capture M with
  | none => rw [e] at r;cases r
  | some c =>
    obtain ⟨v,S⟩ := c
    rw [e] at h r
    obtain ⟨b,t,p,g⟩ := h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj r)
    refine ⟨b.bound,?_,?_⟩
    · rw [← t]
      exact ((p.prepared g).shell z.reserve rfl).1
    rw [← t]
    intro i
    have k := stored_price p g i
    change |S.freeze.p i| ≤ _
    exact abs_le.mpr (by constructor <;> omega)

end FastLDMI.Audit.Signed
