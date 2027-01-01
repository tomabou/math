import FastLDMI.Window.Place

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

/-- A physical passive coordinate of an active group rises. -/
theorem rising {i j : V} (p : 0 < s.stamp (inl i))
    (v : d.group j = d.group i) (n : ¬0 < s.stamp (inl j)) :
    d.step x.m j = 1 := by
  have a := (d.step_neg x.m i).mpr ((w.active _).mp p)
  have b := mt ((d.step_neg x.m j).mp) (mt ((w.active _).mpr) n)
  have g := d.options x.m j
  have k : d.step x.m j ≠ 0 := by
    rw [ne_eq,d.step_zero,w.motion.same v,← d.step_zero x.m]
    omega
  omega

theorem inactive (a : d.step x.m i = 1) : d.rate i = 0 := by
  by_cases e : d.mode i = .full
  · rw [Decision.step,e] at a
    simp only at a
    split at a
    · exact if_pos (by assumption)
    omega
  simp [Decision.rate,w.motion.blank e]

theorem selected (n : 0 < s.stamp (inl i)) :
    d.rate i = s.label (display x t) (inl i) := by
  rw [← w.label,Decision.rate]
  split
  · have h := (w.active i).mp n
    exact (w.motion.blank (i:=i) (by unfold Decision.down at h; grind)).symm
  rfl

theorem offset (n : 0 < s.stamp (inl i)) (j : V) :
    s.label (display x t) (inl i) * (display x t).B (inl j) (s.tag (inl i)) =
      d.rate i * tight x.q x.B j (d.group i) := by
  rw [w.selected n,w.target]
  by_cases u : d.group i ∈ t
  · have p := (w.motion.same (w.motion.consistent i)).symm.trans (w.valid.shape.special u).1
    rw [← w.label,w.motion.blank (by rw [p]; decide),zero_mul,zero_mul]
  rw [mark,if_neg u]; rfl

end Departure

end
end FastLDMI.Gliding
