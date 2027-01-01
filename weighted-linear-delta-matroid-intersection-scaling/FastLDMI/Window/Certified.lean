import FastLDMI.Window.Crossing

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f : V → K} {t : Finset V} {z : Trace (H V)}
variable {s : State (H V) K} {c : ℤ} {r : H V → ℕ} {m n : ℕ}
  {v : H V → Option (H V)} {a b : Option (H V)}

namespace Departure
variable (w : Departure x t s P Y L d u c θ)
include w

variable [DecidableEq K] (b₀ : ∀ i, r i < m) (i₀ : Function.Injective r)
    (g : Election s (display (stage P.mate x d u) t) (schedule s r m) (dilate m) r v)
include b₀ i₀ g

theorem first {i : H V} (a : (tie s r m v).on i) :
    Lead (schedule s r m) (dilate m (s.born i))
      (Trace.row (display (stage P.mate x d u) t) (s.tag i)) (v (s.tag i)) :=
  judge w.scan (schedule_ok w.scan b₀) i₀ g
    (w.scan.valid.eligible ((w.keys b₀ v i).mp a)).active
    (w.accessible b₀ ((w.keys b₀ v i).mp a))

theorem ordered : (tie s r m v).Ordered (display (stage P.mate x d u) t) := by
  have q : (tie s r m v).rank = schedule s r m := by funext a; cases a <;> rfl
  constructor
  · intro i l
    have k := (w.keys b₀ v _).mp l
    have e : 1 ≤ s.born i := w.scan.valid.prev (w.scan.valid.eligible k).active
    exact lt_of_le_of_lt (by simpa [dilate] using (dilate_mono m).monotone e)
      (later w.scan k r m)
  · intro i j l p
    have v₀ := (w.keys b₀ v _).mp l
    have v₁ := (w.keys b₀ v j).mp (by unfold Trace.on; rw [← p]; exact l)
    exact Option.some.inj (unique_time w.scan b₀ i₀ (a := some i) (b := some j) v₀ v₁ p)
  · intro i l
    exact (w.group_all _ _).mpr (w.scan.valid.shape.fix i)
  · intro i l p
    exact (w.scan.valid.passive i).not_gt ((w.keys b₀ v _).mp p)
  · intro i l
    exact w.cell ((w.keys b₀ v _).mp l)
  · intro i l j n p
    have u := (w.first b₀ i₀ g l).contact.1.2
    rw [q]
    rw [← (State.has_tag ((w.group_all _ _).mp p)).2.2] at u
    exact lt_of_le_of_lt u (later w.scan ((w.keys b₀ v _).mp n) r m)
  · intro i l
    have p := w.first b₀ i₀ g l
    unfold Trace.sees
    rw [q]
    refine ⟨p.contact.1.1,p.contact.2,fun j h n => ?_⟩
    by_cases e : schedule s r m j ≤ dilate m (s.born i)
    · exact p.early _ ⟨⟨h,e⟩,n⟩
    exact le_trans p.contact.1.2 (le_of_not_ge e)

end Departure

end
end FastLDMI.Gliding
