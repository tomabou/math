import NR15.Digit.Stage

/-! Transport the exact per-digit cost across row compression and doubling. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Digit
open NR53 NR53.Phase
variable {F : Type} [Field F] [DecidableEq F] {ε σ : ℝ}
  {r p r' p' k : ℕ}

def scale (σ : ℝ) (k d : ℕ) :=
  ⌈(k:ℝ)^σ * k * (↑(k+1:ℕ):ℝ)^d⌉₊

theorem limit_le (d : ℕ) (a : r' ≤ k*r) (b : p' ≤ k*p) :
    lag d r' p' ≤ (k+1)^d * lag d r p := by
  have h : p'+r' ≤ k*(p+r) := by rw [mul_add]; exact Nat.add_le_add b a
  unfold lag
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (logFactor_scale h) _

theorem rate_le (d : ℕ) (hs : 0 ≤ σ) (a : r' ≤ k*r) (b : p' ≤ k*p) :
    rate σ d r' p' ≤ (scale σ k d:ℝ)*rate σ d r p := by
  have l : ((logFactor (p'+r'):ℝ)^d) ≤ (↑(k+1:ℕ):ℝ)^d * (logFactor (p+r):ℝ)^d := by
    exact_mod_cast (limit_le d a b)
  have q : (r':ℝ)^σ ≤ (k:ℝ)^σ*(r:ℝ)^σ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast a) hs
  have t : (p':ℝ) ≤ (k:ℝ)*p := by exact_mod_cast b
  unfold rate
  refine (mul_le_mul (mul_le_mul q t (by positivity) (by positivity)) l
    (by positivity) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  exact le_of_eq (by ring)

theorem higher_reserve {I : Type*} {X Y : Type} {v : I → X} {w : I → Y}
    {T : I → ℝ} {P Q : I → ℕ} (p : Paced F v w T P)
    (k : ℕ) (le : ∀ i, P i ≤ k*Q i) : Paced F v w T Q := by
  obtain ⟨b,C,D,h⟩ := p
  refine ⟨b,C,D*k,fun i q K z c => h i q K z ?_⟩
  rw [mul_assoc] at c
  exact (Nat.mul_le_mul_left D (le i)).trans c

theorem dimensions (t : Phase.Trial F) :
    t.x.rows ≤ 2*t.source.val.rows ∧ t.x.pairs ≤ 2*width t.source := by
  rw [t.rows,t.pairs]
  unfold width height
  omega

theorem trial_bill (t : Phase.Trial F) (d : ℕ) (hp : 0 < ε) :
    (ofTrial t).bill (3/2+ε) d ≤ (scale (3/2+ε) 2 d:ℝ) *
      allowance (ε-1/6) d t.source := by
  unfold allowance
  rw [exponent_eq]
  exact rate_le d (by positivity) (dimensions t).1 (dimensions t).2

theorem trial_limit (t : Phase.Trial F) (d : ℕ) :
    (ofTrial t).limit d ≤ (2+1)^d * reserve d t.source.val := by
  rw [reserve,dite_eq_left t.source.property]
  exact limit_le d (dimensions t).1 (dimensions t).2

def Passes.solve (h : 0 < ε) (a : Passes F (3/2+ε)) : Solver F ε where
  degree := a.degree
  delay := a.delay
  next := fun t => a.next (ofTrial t)
  valid := fun t => a.valid (ofTrial t)
  cost := higher_reserve ((a.cost.pull ofTrial).grow (scale (3/2+ε) 2 a.degree)
    (fun i => trial_bill i _ h)) ((2+1)^a.delay) (fun i => trial_limit i _)

theorem of_passes (h : 0 < ε) (a : Passes F (3/2+ε)) : Goal F ε :=
  (a.solve h).goal h

theorem of_improvement
    (base : ∀ μ : ℝ, 0 < μ → Nonempty (Passes F (2+μ)))
    (step : ∀ (d : ℕ) (μ : ℝ), 0 < μ →
      Nonempty (Passes F (Cost.beta d + μ/2)) →
      Nonempty (Passes F (Cost.beta (d+1) + μ))) (h : 0 < ε) : Goal F ε :=
  (Cost.improve (P:=fun σ => Nonempty (Passes F σ)) base step h).elim (of_passes h)

end NR15.Digit
