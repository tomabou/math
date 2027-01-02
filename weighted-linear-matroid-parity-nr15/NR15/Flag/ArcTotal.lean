import NR15.Flag.ArcPacket
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 480000
noncomputable section
namespace NR15.Canvas.Arc
open NR53 NR53.Nested NR53.Nested.Grove Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r l d : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F} {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}
  {H : ι → ℕ} {u : Ids}

/-- The root supports at each depth are disjoint. -/
theorem zone_sum (g : w.Sound) :
    (∑ t ∈ range w.roots.1, #(w.area (w.roots.2 t))) ≤
      w.width * (logFactor w.width+1) := by
  have a (t) : #(w.area (w.roots.2 t)) =
      #((range w.width).filter fun i => i ∈ w.area (w.roots.2 t)) := by
    congr 1
    ext; simp [area]
  conv_lhs => arg 2; ext t; rw [a t]
  simp only [card_filter]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g:=fun _ => logFactor w.width+1) (fun i _ => ?_)) (by simp)
  rw [← card_filter,← card_range (logFactor _ + 1)]
  apply card_le_card_of_injOn (fun t => w.level (w.roots.2 t))
  · intro t _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      ((area_le _ _).trans (Nat.le_add_right _ 2))))
  · intro t ht v hv e
    obtain ⟨a,b⟩ := mem_filter.mp ht
    obtain ⟨c,d⟩ := mem_filter.mp hv
    obtain ⟨u,f⟩ := is_root (mem_range.mp a)
    obtain ⟨l,z⟩ := is_root (mem_range.mp c)
    exact root_inj (mem_range.mp a) (mem_range.mp c) (g.separated u l f z e b d)

def rate (s : ℝ) (w : Grove) (h : ℕ) :=
  (reach w h:ℝ)^(s-1) * (((w.mass:ℝ)+w.width) * ((logFactor w.width:ℝ)+1))

theorem compact (g : Short w h) (a : 2 ≤ s) :
    ∑ t ∈ range w.roots.1, span s w t ≤ rate s w h := by
  have z : (∑ t ∈ range w.roots.1, ((w.piece t).d + (sites w t).1)) ≤
      (w.mass+w.width) * (logFactor w.width+1) := by
    rw [sum_add_distrib,add_mul]
    exact Nat.add_le_add g.toSound.degrees
      ((sum_le_sum (fun t _ => count w t)).trans (zone_sum g.toSound))
  have f : (∑ t ∈ range w.roots.1, (((w.piece t).d + (sites w t).1:ℕ):ℝ)) ≤
      ((w.mass:ℝ)+w.width) * ((logFactor w.width:ℝ)+1) := by exact_mod_cast z
  refine le_trans ?_ (mul_le_mul_of_nonneg_left f (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro t m
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (g.degree (mem_range.mp m))) (by linarith)) (by positivity)

def invoice (s : ℝ) (w : Grove) (h : ℕ) := solveCost w h s + rate s w h

theorem units_total (g : Short w h) (a : 2 ≤ s) :
    ∑ t ∈ range w.roots.1, units s w t ≤ invoice s w h := by
  unfold units
  rw [sum_add_distrib]
  exact add_le_add (total g a) (compact g a)

theorem area (w : Grove) (h : ℕ) (s : ℝ) : w.overhead ≤ invoice s w h :=
  (small w h s).trans (le_add_of_nonneg_right (by unfold rate;positivity))

end NR15.Canvas.Arc

