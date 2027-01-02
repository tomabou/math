import NR53.SlotLedger
import NR53.SquareSolver

/-! Uniform conversion to the rate shared by all ordinary problems in one digit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Ordinary.Route
open Finset
variable {F : Type} [Field F] {r m N k L : ℕ} {x : Input F} {u : Answer}
  {δ : ℝ} {I : Type*} {f : Service F}
variable [DecidableEq F] {v R : ℕ}
open NR53.Interval
variable {g t q A M : ℕ} {H : ℝ}

theorem slot_rate (h : 0 < δ) (p : 0 < x.rows) (a : x.rows ≤ v^12) (b : spanSize x ≤ N)
    (z : 0 < M) (l : M ≤ v^9) (c : 0 < A) (d : A*v^12 ≤ M^2)
    (n : q ≤ g+3*A*logFactor x.rows) (w : t ≤ 12*x.rows*logFactor x.rows) {C : ℝ} (hc : 625 ≤ C) :
    let H := tilt v M
    (2+2*(A:ℝ)+q+q*(1+H)+t/(Real.sqrt x.rows*H))*oneRate (2+δ) x ≤
      C*((slot v M g:ℝ)*rate δ v N) := by
  intro H
  have y := tilt_one z l
  have hp : 0 < H := zero_lt_one.trans_le y
  have k : 0 < v := Nat.pos_of_ne_zero fun i => by have := p.trans_le a;simp [i] at this
  obtain ⟨i,j,s⟩ := slot_scale (g:=g) k z l a d
  let P := multiplier δ (v^12) N
  have e : 0 ≤ P := (Nat.cast_nonneg _).trans (multiplier_ge (p.trans_le a) h.le N)
  have r := quota h.le p a b
  have f := zero_le_one.trans ((fast_charge F h).one p)
  refine (mul_le_mul_of_nonneg_right (bent_factor p c y n w) f).trans ?_
  calc
    _ = (13*A*H+3*g*H+12*Real.sqrt x.rows/H)*(logFactor x.rows * oneRate (2+δ) x) := by ring
    _ ≤ (13*A*H+3*g*H+12*Real.sqrt x.rows/H)*(25*x.rows*P) := mul_le_mul_of_nonneg_left r (by positivity)
    _ = (325*((A:ℝ)*H*x.rows)+75*((g:ℝ)*H*x.rows)+300*(Real.sqrt x.rows/H*x.rows))*P := by ring
    _ ≤ 625*((slot v M g:ℝ)*P) := by
      rw [← mul_assoc (625:ℝ)]
      apply mul_le_mul_of_nonneg_right _ e
      unfold slot
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
      have nn : (0:ℝ) ≤ g*↑(v^21/M:ℕ) := by positivity
      unfold H
      linarith only [i,j,s,nn]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg _) e)

theorem charge_square (h : 0 < δ) (p : 0 < x.rows)
    (a : x.rows ≤ v^12) (b : spanSize x ≤ N) :
    SquareRoot.price x.rows * oneRate (2+δ) x ≤
      6250*(((v^18:ℕ):ℝ)*rate δ v N) := by
  let P := multiplier δ (v^12) N
  have e : 0 ≤ P := (Nat.cast_nonneg _).trans (multiplier_ge (p.trans_le a) h.le N)
  have r := quota h.le p a b
  have k : (x.rows:ℝ) ≤ (v:ℝ)^12 := by exact_mod_cast a
  have s : Real.sqrt x.rows ≤ (v:ℝ)^6 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,k.trans_eq (by ring)⟩
  unfold SquareRoot.price
  rw [mul_assoc]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 250))
    (r.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k
      (by norm_num : (0:ℝ) ≤ 25)) e))
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans ((fast_charge F h).one p)))
    (by positivity)).trans_eq (by rw [Nat.cast_pow];unfold rate;ring)

/-! Both routine prices depend on the measured gain. The singleton routine has no partial batches. -/
theorem bill_slot_fast (h : 0 < δ) (w₀ : Valid (x,u)) (p : 0 < x.rows)
    (a : x.rows ≤ v^12) (b : spanSize x ≤ N) (s : ℕ) :
    let g := additions x u (output (fast F) x u x.rows)
    bentBill (oneRate (2+δ)) (fast F) x u x.rows ≤
      42000*((slot v (allot v s 8) g:ℝ)*rate δ v N) := by
  intro g
  have l := fast_charge F h
  have y : 0 < v := Nat.pos_of_ne_zero fun i => by have := p.trans_le a;simp [i] at this
  have z := allot_pos y (by decide : 8 ≤ 9) s
  obtain ⟨q,t,w,j⟩ := l.pays_bent (zero_lt_one.trans_le (tilt_one z (allot_le ..))) w₀ p x.rows
  have d := w.tour.gain_price
  have m := before_exit w₀ p (fast F) x.rows x.rows
  have n : q ≤ g+3*cubefloor x.rows*logFactor x.rows :=
    d.trans (Nat.add_le_add_right (Nat.sub_le_sub_right m _) _)
  exact j.trans (slot_rate h p a b z (allot_le ..) (cubic_pos p) (cube_allot y a s)
    n w.tour.total.1 (by norm_num))

theorem bill_slot_unit (h : 0 < δ) (v₀ : Valid (x,u)) (p : 0 < x.rows)
    (a : x.rows ≤ v^12) (b : spanSize x ≤ N) (s : ℕ) :
    let f := unitService (HI.first F)
    bentBill (oneRate (2+δ)) f x u x.rows ≤
      42000*((slot v (allot v s 6) (additions x u (follow x u x.rows)):ℝ)*rate δ v N) := by
  intro f
  have c := unit_charged F h
  have y : 0 < v := Nat.pos_of_ne_zero fun i => by have := p.trans_le a;simp [i] at this
  have z := allot_pos y (by decide : 6 ≤ 9) s
  obtain ⟨i,k,w,g⟩ := c.pays_bent (zero_lt_one.trans_le (tilt_one z (allot_le ..))) v₀ p x.rows
  have j := fits_min f x u x.rows i k w
  have cap : f.capacity x.rows = 1 := rfl
  rw [cap] at j g
  have bnd : i ≤ additions x u (follow x u x.rows) := by
    have eq := (one_count j).trans (before_exit v₀ p f x.rows x.rows)
    unfold additions follow output
    unfold f at eq
    omega
  exact g.trans (slot_rate h p a b z (allot_le ..) (by decide : 0 < 1) (single_allot y s)
    (bnd.trans (Nat.le_add_right _ _)) w.tour.total.1 (by norm_num))

end NR53.Ordinary.Route
