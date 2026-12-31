import Rank2.Forest.Closed
import Rank2.Forest.Violation

/-! Exterior progress when one member of a failing pair lies in B.
In the remaining case the four input-line inclusions hold, so the
pair transfer has to vanish. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

variable {m : ℕ} {K : Type} [Field K] {B : Support m} {T : Tree B}
    {C : Mid m K} {π : Left m K} {b : Right m K} {j s : Fin m} {t : Fin m → K}

theorem pair_cases {i : Fin m} (h : pairMask s j i = true) : i = s ∨ i = j :=
  of_decide_eq_true h

theorem both_inside (C : Mid m K) (π : Left m K) (b : Right m K) (t : Fin m → K)
    (hs : B s = true) (hj : B j = true) :
    Vanishes (outsideRow π C B) C b (pairMask s j) t := by
  have h : Local (outsideRow π C B) C b B :=
    local_silent fun _ hi => row_inside π C hi
  exact h.vanishes_pair hs hj (fun _ hi => pair_cases hi) t

theorem crossing_quiet (ho : T.Oriented C b) (hl : Live B b) (hj : col b j ≠ 0)
    (hs : B s = true) (hj' : B j = false)
    (hp : π * mask B K = π) (hz : π*b = 0)
    (hd : orient C b s s = 0)
    (h : ¬Exposes T b C j s t) : Vanishes (outsideRow π C B) C b (pairMask s j) t := by
  let a := outsideRow π C B
  have h₁ : ¬Found T b C j t := fun he => h (Or.inl he)
  have h₀ : row a s = 0 := row_inside _ _ hs
  have hi : pairMask s j s = true := by simp [pairMask]
  have hjm : pairMask s j j = true := by simp [pairMask]
  suffices Local a C b (pairMask s j) from this.vanishes_pair hi hjm (fun _ he => pair_cases he) t
  by_cases he : row a j = 0
  · apply local_silent
    intro i hi
    rcases pair_cases hi with rfl | rfl <;> assumption
  have hb := primary_along ho hl hj h₁
  have hbb := secondary_along ho hl hj h₁
  have hc := crossing_along ho hl hj hs h
  have hzj : row a j * col b j = 0 := hb.zero hp hz hj'
  have hpar {v : Vec K} (hv : row a j * v = 0) : ∃ y : K, v = y • col b j :=
    (parallel hj).mp ((same_kernel he hj (by rw [hzj]; rfl)).mp (by rw [hv]; rfl))
  apply local_closed
  · intro i hi
    unfold direct
    rcases pair_cases hi with rfl | rfl
    · rw [h₀,Matrix.zero_mul]; rfl
    · rw [hzj]; rfl
  · intro r u hr hu
    rcases pair_cases hr with rfl | rfl <;> rcases pair_cases hu with rfl | rfl
    · exact (parallel (hl _ hs)).mp hd
    · obtain ⟨x,hx⟩ := hb
      exact ⟨x,hx _ hs⟩
    · exact hpar (hc.zero hp hz hj')
    · exact hpar (hbb.zero hp hz hj')

theorem crossing_progress (ho : T.Oriented C b) (hl : Live B b) (hj : col b j ≠ 0)
    (hs : B s = true) (hj' : B j = false)
    (hp : π * mask B K = π) (hz : π*b = 0)
    (hd : orient C b s s = 0)
    (h : ¬Vanishes (outsideRow π C B) C b (pairMask s j) t) : Exposes T b C j s t :=
  by_contradiction fun he => h (crossing_quiet ho hl hj hs hj' hp hz hd he)

end Rank2.Forest
