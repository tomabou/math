import Rank2.Prime.Spread

/-! A row-constant normalized slope reconstructs the first columns of the oriented word in odd characteristic. -/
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

def slopeValue (W : Cells m K) (u : Fin m → K) (i j : Fin m) :=
  (2 * P W i j - u j) / H W i j

theorem Slopes.value (h : Slopes W u) (e : Edge W i j) (g : Edge W i k) :
    H W i j * slopeValue W u i k = 2 * P W i j - u j := by
  rw [slopeValue,←mul_div_assoc,div_eq_iff g,mul_comm]
  exact (h e g).symm

namespace Chord
variable {w : Fin m × Bool → ℕ} {c : K}

theorem Orientation.edge_center (h : Orientation W w r c) (e : Edge W i j) :
    2 * (r j * (digit K (labels w j i) - 1)) + r j = H W i j * (c/r i) := by
  have h₁ := h.site i
  have h₂ := h.common
  rw [h.on e,sign]
  have he : (r i*r j/c)*(1-2*digit K (labels w i j))*(c/r i) =
      r j * (1-2*digit K (labels w i j)) := by field_simp
  rw [he]
  linear_combination 2*r j * pair K h.word e

theorem Orientation.gap_center (h : Orientation W w r c) (hw : Standard W) (hn : Far W i j) :
    2 * (r j * (digit K (labels w j i) - 1)) + r j = -gap W j i := by
  rw [h.off (hw.sym hn),sign]
  ring

theorem Orientation.odd (h : Orientation W w r c) (hw : Standard W)
    (hs : Sums W u) (hl : Slopes W u) (hq : ∀ i, Edge W i (q i)) (ht : (2:K) ≠ 0) :
    Shadow W := by
  apply h.shadow hw (fun i => (u i + r i)/2)
    (fun i => (c/r i - slopeValue W u i (q i))/2)
  intro i j hn
  apply mul_left_cancel₀ ht
  rw [mul_sub,mul_add,mul_div_cancel₀ _ ht,mul_left_comm (2:K) (H W i j),
    mul_div_cancel₀ _ ht]
  by_cases e : Edge W i j
  · have hh := hl.value e (hq i)
    linear_combination -h.edge_center e - hh
  have h' : Far W i j := ⟨hn,not_not.mp e⟩
  have hg := h.gap_center hw h'
  rw [gap] at hg
  rw [h'.2,zero_mul]
  linear_combination hs (hw.sym h') - hg

end Chord

theorem shadow_odd {c : K} (hh : Naji.Homogeneous) (hc : Naji.Circle)
    (hg : Naji.Prime (Edge W)) (hw : Standard W) (ht : (2:K) ≠ 0)
    (hm : Magnitude W r c) (hl : Lines W) (ha : Angles W)
    (hs : Sums W u) (hf : Slopes W u) : Shadow W := by
  obtain ⟨w,r',c',ho⟩ := Chord.orientation hg hh hc hw ht hl ha hm
  choose q hq using hg.has
  exact ho.odd hw hs hf hq ht

end Rank2.Prime
