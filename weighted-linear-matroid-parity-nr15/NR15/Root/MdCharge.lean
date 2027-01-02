import NR15.Root.MdDense

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mid.Dense

open NR53 NR53.Nested NR53.Nested.Grove Finset
open NR15.Canvas (Short Lookup)
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F}
variable {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ} {H : ι → ℕ}

open NR15.Flag.Panel
variable {δ : ℝ} {D q a : ℕ}

theorem piece_rate (v : Short w D) (e : 0 < δ) (b : t < w.roots.1)
    (edge : w.breadth ≤ n) (bound : #w.live + 2*D ≤ q) :
    bonus (9/4+δ/2) (w.piece t) ≤
      3 * #(w.shared t) * (q:ℝ)^(1/4+δ/2) * n := by
  unfold bonus
  split
  · rename_i heavy
    have z : 0 < (w.piece t).d := (Nat.zero_le _).trans_lt heavy
    have p : (w.piece t).d ≤ 3*#(w.shared t) := by
      have e := v.toSound.degree t
      omega
    have m : ((w.piece t).d:ℝ) ≤ 3*#(w.shared t) := by exact_mod_cast p
    have h : (w.piece t).size ≤ n :=
      (Nat.le_succ _).trans ((Grove.flat w t).trans edge)
    have g := (v.degree b).trans bound
    rw [wideTime,show (9:ℝ)/4+δ/2-1 = 1+(1/4+δ/2) by ring,
      Real.rpow_add (Nat.cast_pos.mpr z),Real.rpow_one]
    gcongr
  · positivity

theorem total_rate (v : Short w D) (e : 0 < δ)
    (edge : w.breadth ≤ n) (bound : #w.live + 2*D ≤ q) (lim : Limits h q a) :
    (∑ t ∈ range w.roots.1, bonus (9/4+δ/2) (w.piece t)) ≤
      3 * ((logFactor n:ℝ)+1) * fee δ h a n := by
  refine (sum_le_sum fun t b => piece_rate v e (mem_range.mp b) edge bound).trans ?_
  rw [← sum_mul,← sum_mul,← mul_sum]
  have w₀ : w.width ≤ n := by unfold Grove.breadth at edge;omega
  have r : (∑ t ∈ range w.roots.1, (#(w.shared t):ℝ)) ≤
      q * ((logFactor n:ℝ)+1) := by
    exact_mod_cast v.toSound.width_sum.trans
      (Nat.mul_le_mul (show #w.live ≤ q by omega) (Nat.add_le_add_right (logFactor_mono w₀) _))
  have q₀ : (q:ℝ)*(q:ℝ)^(1/4+δ/2) = (q:ℝ)^(5/4+δ/2) := by
    rw [show (5:ℝ)/4+δ/2 = 1+(1/4+δ/2) by ring]
    rcases q.eq_zero_or_pos with l|l
    · rw [l,Nat.cast_zero,zero_mul,Real.zero_rpow (by linarith)]
    rw [Real.rpow_add (Nat.cast_pos.mpr l) (1:ℝ) (1/4+δ/2),Real.rpow_one]
  calc
    _ ≤ 3 * (q * ((logFactor n:ℝ)+1)) * (q:ℝ)^(1/4+δ/2) * n := by gcongr
    _ = 3 * ((logFactor n:ℝ)+1) * (q*(q:ℝ)^(1/4+δ/2)*n) := by ring
    _ ≤ _ := by
      rw [q₀,fee]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_right (lim.inner_rate e) (Nat.cast_nonneg _)).trans_eq
        (by ring)

def envelope (δ : ℝ) (w : Grove) (D : ℕ) :=
  Replace.Partial.effort w D +
    (totalCost (9/4+δ/2) w D + (w.width:ℝ)*D*(3*D:ℕ))

theorem constrained (v : Short w D) (e : 0 < δ)
    (z : Canvas.Size w n h D) (bound : #w.live + 2*D ≤ q) (lim : Limits h q a) :
    envelope δ w D ≤ Press.bill δ h a n := by
  let u := fee δ h a n
  let l := (logFactor n:ℝ)+1
  have aa : ((h*h:ℕ):ℝ)*n ≤ u := lim.area e.le n
  have a0 : w.overhead ≤ u := z.area.trans (by simpa using aa)
  have a1 : w.width ≤ n := by have b := z.breadth; unfold Grove.breadth at b;omega
  have a2 : D ≤ h := z.depth
  have a3 : w.mass ≤ n := z.mass.trans z.cap
  have a4 : Canvas.reach w D ≤ q := bound
  have b : Replace.Partial.effort w D ≤ u+u := by
    refine add_le_add a0 (le_trans ?_ aa)
    rw [Nat.cast_mul,mul_comm _ (n:ℝ),← pow_two]
    gcongr
  have d : (w.width:ℝ)*D*(3*D:ℕ) ≤ 3*u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left aa (by norm_num))
    push_cast
    calc
      _ ≤ (n:ℝ)*h*(3*h) := by gcongr
      _ = _ := by ring
  have m : (w.mass:ℝ)*w.breadth ≤ u :=
    (mul_le_mul (Nat.cast_le.mpr z.mass) (Nat.cast_le.mpr z.breadth)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans aa
  have j : (Canvas.reach w D:ℝ) ^ ((9:ℝ)/4+δ/2-1) *
      ((w.mass:ℝ)*(logFactor w.width+1:ℝ)) ≤ l*u := by
    rw [show (9:ℝ)/4+δ/2-1 = 5/4+δ/2 by ring]
    have p := (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr a4)
      (by positivity : (0:ℝ) ≤ 5/4+δ/2)).trans (lim.inner_rate e)
    refine (mul_le_mul p (mul_le_mul (Nat.cast_le.mpr a3) (add_le_add_left
      (Nat.cast_le.mpr (logFactor_mono a1)) _) (by positivity) (by positivity))
      (by positivity) (by positivity)).trans_eq ?_
    unfold l u fee
    ring
  have sum := total_rate v e z.breadth bound lim
  refine (add_le_add b (add_le_add
    (add_le_add (add_le_add (add_le_add m j) a0) sum) d)).trans ?_
  change u+u+(u+l*u+u+3*l*u+3*u) ≤ 1000*l*u
  have y : 0 ≤ u := by unfold u fee;positivity
  linarith only [y,show u ≤ l*u from le_mul_of_one_le_left y
    (le_add_of_nonneg_left (Nat.cast_nonneg _))]

end NR15.Root.Mid.Dense

