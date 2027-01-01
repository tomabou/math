import FastLDMI.Window.Election

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}
variable {s : State (H V) K} {c : ℤ} {r : H V → ℕ} {m n : ℕ}
  {v : H V → Option (H V)} {a b : Option (H V)}

namespace Departure
variable (w : Departure x t s P Y L d u c θ)
include w

variable [DecidableEq K] (b₀ : ∀ i, r i < m)
include b₀

theorem accessible {i : H V} (a₀ : 0 < s.stamp i) :
    applicable s (display x t) (display (stage P.mate x d u) t) (schedule s r m)
      (dilate m (s.born i)) {s.tag i} := by
  intro y h a n
  have k := (schedule_ok w.scan b₀).live a |>.mpr n.1
  cases y with
  | inr j => exact w.permanent_artificial j _
  | inl j =>
    cases a with
    | none => rfl
    | some l =>
      cases l with
      | inr l => exact ((w.stationary l).not_gt k).elim
      | inl l =>
        have b : s.tag (inl j) = s.tag i := by
          rw [mem_singleton.mp h,w.scan.valid.shape.fix]
        have e : ¬0 < s.stamp (inl j) := by
          rw [mem_singleton.mp h,w.scan.valid.passive]; simp
        have p : s.tag (inl j) ≠ s.tag (inl l) := by
          intro z
          have u := later w.scan (i := inl l) k r m
          rw [← (State.has_tag z).2.2,(State.has_tag b).2.2] at u
          exact u.not_ge n.2
        cases i with
        | inr i => exact ((w.stationary i).not_gt a₀).elim
        | inl i =>
          exact w.permanent_eq k (w.rising a₀ (w.group.mpr b) e) (Or.inl (mt w.group.mp p))

theorem short {A : Finset (H V)}
    (p : ∀ j, inl j ∈ A → d.step x.m j = 1 ∧ d.mode j ≠ .full) :
    applicable s (display x t) (display (stage P.mate x d u) t) (schedule s r m) n A := by
  intro y h a n
  have k := (schedule_ok w.scan b₀).live a |>.mpr n.1
  cases y with
  | inr j => exact w.permanent_artificial j _
  | inl j =>
    cases a with
    | none => rfl
    | some l =>
      cases l with
      | inr l => exact ((w.stationary l).not_gt k).elim
      | inl l => exact w.permanent_eq k (p _ h).1 (Or.inr (p _ h).2)

end Departure

end
end FastLDMI.Gliding
