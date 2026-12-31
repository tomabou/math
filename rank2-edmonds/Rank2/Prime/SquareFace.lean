import Rank2.Prime.Face
import Rank2.Prime.Half

/-! Rectangles along two edges. In the one-sided case the opposite pair of endpoints is available whenever the original pair carries no mark. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
variable {f g r u v w : Fin m → K} {Z : Cells m K}

open scoped Matrix
variable {p q : Fin m → Fin m}

namespace Compare
variable {A : Set (Fin m)} (h : Compare W Z p A)
include h

theorem openBox (ht : Full W ∨ Half W)
    (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) (hl : l ∈ A)
    (e : Edge W i k) (f : Edge W l j) (b : H W i j = 0)
    (u : H W i l = 0) (v : H W k j = 0) :
    deltaQ W Z i j - deltaQ W Z i l = deltaQ W Z k j - deltaQ W Z k l := by
  have hn : Far W i j := ⟨fun eq => h.left.back e (eq ▸ v),b⟩
  by_cases a : Locked W i j
  · exact h.locked hi hj hk hl e f a u v
  simp only [Locked,h.left.defect_eq,not_or,not_not] at a
  rcases ht with hf|hs
  · exact (hf hn a.1).elim
  have hk' := hs.alt e (fun hu => hs.on hn hu a.1)
  have hl' := hs.alt (h.left.back f) (fun hu => hs.on (h.left.sym hn) hu a.2)
  have hne : k ≠ l := fun eq => e (eq ▸ u)
  have hd : Locked W k l := .inl (by rw [h.left.defect_eq]; exact hs.on (hs.inside hk' hl' hne) hk')
  linear_combination h.locked hk hl hi hj (h.left.back e) (h.left.back f) hd v u

theorem joined (ht : Full W ∨ Half W)
    (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) (hl : l ∈ A)
    (e : Edge W i k) (f : Edge W l j) (b : Edge W i j) :
    deltaQ W Z i j - deltaQ W Z i l = deltaQ W Z k j - deltaQ W Z k l := by
  by_cases u : Edge W i l
  · rw [h.along hk hj hi (h.left.back e) b,h.along hk hl hi (h.left.back e) u]
    ring
  by_cases v : Edge W k j
  · rw [h.along hi hl hj b (h.left.back f),h.along hk hl hj v (h.left.back f)]
    ring
  by_cases c : Edge W k l
  · have h₂ := h.along hk hj hl c f
    have h₃ := h.along hi hl hj b (h.left.back f)
    -- The common edge gives the same difference at both endpoints.
    rw [h.skew f] at h₃
    linear_combination -h₃ - h₂
  linear_combination h.openBox ht hk hl hi hj (h.left.back e) (h.left.back f)
    (not_not.mp c) (not_not.mp v) (not_not.mp u)

theorem box (ht : Full W ∨ Half W)
    (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) (hl : l ∈ A)
    (e : Edge W i k) (f : Edge W l j) :
    deltaQ W Z i j - deltaQ W Z i l = deltaQ W Z k j - deltaQ W Z k l := by
  by_cases b : Edge W i j
  · exact h.joined ht hi hj hk hl e f b
  by_cases u : Edge W i l
  · linear_combination -h.joined ht hi hl hk hj e (h.left.back f) u
  by_cases v : Edge W k j
  · linear_combination -h.joined ht hk hj hi hl (h.left.back e) f v
  exact h.openBox ht hi hj hk hl e f (not_not.mp b) (not_not.mp u) (not_not.mp v)

end Compare

end Rank2.Prime
