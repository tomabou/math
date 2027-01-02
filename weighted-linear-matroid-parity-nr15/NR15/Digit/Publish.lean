import NR15.Digit.Solver
import NR53.TieLabOutputTime

/-! Every output cell is written by the original scalar loop, including
the payment of any outstanding reserve. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Digit
open NR53 NR53.Flow NR53.Phase Finset
variable {F : Type} [Field F] [DecidableEq F] {ε : ℝ}

section
variable (x : Input F) (s : Mem Bool)

omit [Field F] [DecidableEq F] in
/-- At nondegenerate inputs exactly `pairs` entries are copied. Boolean entries retain
their original pair number and the default outside this range is false. -/
theorem output_bit (a : 0 < x.rows) (i : ℕ) :
    tab false (outputCells x) s i = if i < x.pairs then s i else false := by
  rw [outputCells,ite_eq_left a]
  rfl

omit [Field F] [DecidableEq F] in
theorem empty_mask (h : x.rows = 0 ∨ x.pairs = 0) :
    tab false (outputCells x) s = noneChosen := by
  have k : outputCells x = 0 := by unfold outputCells;split <;> omega
  rw [k]
  funext i
  simp [tab,noneChosen]

omit [DecidableEq F] in
theorem output_correct (c : x.correct s) : x.correct (tab false (outputCells x) s) := by
  by_cases h : 0 < x.rows ∧ 0 < x.pairs
  · have e : x.decode (tab false (outputCells x) s) = x.decode s := by
      ext i
      simp [Input.decode,output_bit x s h.1]
    rw [Input.correct,e]
    exact c
  rw [empty_mask x s (by omega)]
  exact empty_correct x h

end

theorem charged_publication {T : ℝ} {n t r C D q : ℕ}
    (a : 1 ≤ T) (w : (n:ℝ) ≤ T) (u : r ≤ D*q)
    (h : (t:ℝ) ≤ C*T*(1+((D*q:ℕ):ℝ))) :
    ((t+(8+n*(r+4)):ℕ):ℝ) ≤ (( (C+12)*(D+1):ℕ):ℝ) * (T * (1+(q:ℝ))) := by
  have p : 0 ≤ T := zero_le_one.trans a
  have b : 1 ≤ T*(1+((D*q:ℕ):ℝ)) := one_le_mul_of_one_le_of_one_le a (le_add_of_nonneg_right (by positivity))
  have v : (r:ℝ)+4 ≤ 4*(1+((D*q:ℕ):ℝ)) := by
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr u,Nat.cast_nonneg (α:=ℝ) (D*q)]
  have z := mul_le_mul w v (by positivity) p
  have d : 1+((D*q:ℕ):ℝ) ≤ ((D+1:ℕ):ℝ)*(1+(q:ℝ)) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) D,Nat.cast_nonneg (α:=ℝ) q]
  refine le_trans (b:=((C+12:ℕ):ℝ)*T*(1+((D*q:ℕ):ℝ))) ?_ ?_
  · simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul] at *
    linarith only [b,h,z]
  rw [Nat.cast_mul (C+12) (D+1)]
  apply (mul_le_mul_of_nonneg_left d
    (show 0 ≤ ((C+12:ℕ):ℝ) * T by positivity)).trans_eq
  ring

omit [Field F] [DecidableEq F] in
theorem output_size (a : 0 < ε) (d : ℕ) (x : Input F) :
    (outputCells x:ℝ) ≤ totalTime (Phase.total (ε-1/6) d) x := by
  unfold outputCells totalTime onActive
  by_cases h : 0 < x.rows ∧ 0 < x.pairs
  · rw [dite_eq_left h,ite_eq_left h.1]
    exact (Nat.cast_le.mpr (show x.pairs ≤ Phase.width ⟨x,h⟩ by
      change x.pairs ≤ 2*x.pairs
      omega)).trans ((covers_new_width ⟨x,h⟩ d a).trans (part_new _ a d))
  rw [dite_eq_right h,show (if 0 < x.rows then x.pairs else 0) = 0 by split <;> omega]
  simp

omit [Field F] [DecidableEq F] in
theorem publication_within {C d k W t : ℕ} {x : Input F}
    (a : 0 < ε) (h : x.bounded W)
    (u : (t:ℝ) ≤ C*(totalTime (Phase.total (ε-1/6) d) x*(1+(reserve k x:ℝ)))) :
    Within (ε-1/6) (5*(2*C)+1) (d+k+1) x.rows x.pairs W t := by
  have b := enough_total F a d
  unfold NR53.totalTime onActive at u
  by_cases w : 0 < x.rows ∧ 0 < x.pairs
  · rw [dite_eq_left w,reserve,dite_eq_left w,Nat.cast_pow] at u
    apply Phase.fits ⟨x,w⟩ h
    have hl : (1:ℝ) ≤ (logFactor (size ⟨x,w⟩):ℝ)^k :=
      one_le_pow₀ (by exact_mod_cast logFactor_pos _)
    refine u.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add_left hl _) (b.nonneg _)) (Nat.cast_nonneg C)).trans_eq ?_)
    unfold Phase.total Phase.allowance
    rw [pow_add]
    push_cast
    ring
  · rw [dite_eq_right w,reserve,dite_eq_right w] at u
    rw [Within,ite_eq_left (show x.rows = 0 ∨ x.pairs = 0 by omega)]
    have z : (t:ℝ) ≤ C*2 := by norm_num at u; linarith only [u]
    have : t ≤ C*2 := by exact_mod_cast z
    omega

/-- An explicit run for any original paired array layout. -/
def Published (F : Type) [Field F] [DecidableEq F] (ε : ℝ) : Prop :=
  ∃ (p : Flow F (Input F) (Mem Bool)) (C d : ℕ), 0 < C ∧
    ∀ (x : Input F) (W : ℕ), x.bounded W →
      ∃ (y : Mem Bool) (t : ℕ), (materialize p).Returns x y t ∧ x.correct y ∧
        Within (ε-1/6) C d x.rows x.pairs W t ∧
        y = tab false (outputCells x) (p.run 0 x).val

theorem Solver.publish (s : Solver F ε) (h : 0 < ε) : Published F ε := by
  have b := enough_total F h s.degree
  obtain ⟨p,C,D,t⟩ := paced_positive (Q:=reserve s.delay) b (s.paid_active h)
  refine ⟨p,5*(2*((C+12)*(D+1)))+1,s.degree+s.delay+1,by omega,?_⟩
  intro x W w
  have u := t x 0 (D*reserve s.delay x) (Nat.zero_le _) le_rfl
  have q : x.correct (p.run 0 x).val := by rw [u.1]; exact correct_positive s.correct x
  refine ⟨tab false (outputCells x) (p.run 0 x).val,
    (p.run 0 x).ticks + (8+outputCells x*((p.run 0 x).extra+4)),?_,
    output_correct _ _ q,?_,rfl⟩
  · rw [Flow.Returns,materialize_run]
    exact ⟨u.2.1,rfl,rfl⟩
  · exact publication_within h w (charged_publication (NR53.total_budget b x)
      (output_size h s.degree x) u.2.2.1 u.2.2.2)

end NR15.Digit
