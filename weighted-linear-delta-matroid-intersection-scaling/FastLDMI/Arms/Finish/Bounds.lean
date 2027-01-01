import FastLDMI.Arms.Finish.Search
open LDMI Finset
open scoped symmDiff

namespace FastLDMI.Arms.Finish
open Dag Scalar Blocking MM
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {A B Z : LDMI.Mat V K} {s t u N : Finset V} {x y i j : V}
    {b k G m n r : ℕ} {l q : List V} {d : Axis V}
    {g : MM.Kernels} {ε S T C D : ℝ}

/-! # Converting counted batches to the two-parameter bound -/

def rate (C D ε : ℝ) : ℝ := 4000+10*Blocking.AxisPivot.rate C D ε

def bound (C D ε : ℝ) (n G : ℕ) : ℝ :=
  rate C D ε * ((n+1:ℕ):ℝ)^(2+ε) * ((G+1:ℕ):ℝ)^(1/2:ℝ)

theorem rate_pos (h : MM.Realizes g ε S T C D) : 0 < rate C D ε := by
  unfold rate
  linarith [Blocking.AxisPivot.rate_pos h]

theorem Width.le (w : Width m b) (a : m ≤ n) :
    (b:ℝ) ≤ 2*((n+1:ℕ):ℝ)^(1/2:ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  have t : (((b-1:ℕ):ℝ))^2 ≤ ((n+1:ℕ):ℝ) := by
    exact_mod_cast (w.lower.trans (a.trans (Nat.le_succ n)))
  have s := Real.sqrt_le_sqrt t
  rw [Real.sqrt_sq (by positivity)] at s
  have e : (1:ℝ) ≤ Real.sqrt ((n+1:ℕ):ℝ) := by
    simp
  rw [Nat.cast_sub w.pos,Nat.cast_one] at s
  linarith

theorem Width.count {f : ℕ} (w : Width m b) (t : f*b ≤ m) : f ≤ b := by
  have h := w.upper
  rw [sq] at h
  exact (lt_of_not_ge fun z => h.not_ge ((Nat.mul_le_mul_right b z).trans t)).le

theorem refresh_le (h : MM.Realizes g ε S T C D) (w : Width (min G n) b) :
    refresh C D ε n b ≤ 5*Blocking.AxisPivot.rate C D ε * ((n+1:ℕ):ℝ)^(2+ε) := by
  let x : ℝ := ((n+1:ℕ):ℝ)
  have x₀ : 0 < x := by unfold x; positivity
  have y := w.le (min_le_right G n)
  have v : ((2*b:ℕ):ℝ) ≤ 4*x^(1/2:ℝ) := by
    unfold x
    push_cast at y ⊢
    linarith
  have u : x^(3/2+ε) * ((2*b:ℕ):ℝ) ≤ 4*x^(2+ε) := by
    calc
      _ ≤ x^(3/2+ε) * (4*x^(1/2:ℝ)) := mul_le_mul_of_nonneg_left v (by positivity)
      _ = 4*(x^(3/2+ε)*x^(1/2:ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add x₀,show (3/2+ε)+(1/2:ℝ) = 2+ε by ring]
  rw [refresh,MM.Schur.first]
  calc
    _ ≤ Blocking.AxisPivot.rate C D ε * (x^(2+ε) + 4*x^(2+ε)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl u) (Blocking.AxisPivot.rate_pos h).le
    _ = _ := by unfold x;ring

theorem toll_bound (h : MM.Realizes g ε S T C D) (a : 0 < b) (r₁ : r ≤ n) :
    ((100*(n+1)+toll n b*(r+1):ℕ):ℝ) ≤ 2000*((n+1:ℕ):ℝ)^(2+ε)*b := by
  have l : ((n+1:ℕ):ℝ)^(2:ℕ) ≤ ((n+1:ℕ):ℝ)^(2+ε) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_cast;omega) (by
      norm_num;linarith [h.positive])
  have j : (100*(n+1)+toll n b*(r+1):ℕ) ≤ 2000*(n+1)^2*b := by
    have u := Nat.mul_le_mul_left (toll n b) (Nat.succ_le_succ r₁)
    have v : (n+1) ≤ (n+1)^2*b :=
      (show n+1 ≤ (n+1)^2 by nlinarith).trans (by
        simpa only [mul_one] using Nat.mul_le_mul_left ((n+1)^2) (show 1 ≤ b from a))
    unfold toll at *
    nlinarith
  exact le_trans (by exact_mod_cast j : _ ≤ (2000:ℝ)*((n+1:ℕ):ℝ)^2*b)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l (by norm_num)) (by positivity))

theorem total_bound {f p s : ℕ} (h : MM.Realizes g ε S T C D)
    (w : Width (min G n) b) (t : f*b ≤ min G n) (r₁ : r ≤ n)
    (p₁ : p ≤ 100*(n+1)) (s₁ : (s : ℝ) ≤ Spent C D ε n b r f) :
    ((p+s:ℕ):ℝ) ≤ bound C D ε n G := by
  let x : ℝ := ((n+1:ℕ):ℝ)^(2+ε)
  have x₀ : 0 ≤ x := by unfold x; positivity
  have l := w.le (min_le_left G n)
  have c := Blocking.AxisPivot.rate_pos h
  have q : (p:ℝ) ≤ ((100*(n+1):ℕ):ℝ) := by exact_mod_cast p₁
  have u : (f:ℝ)*refresh C D ε n b ≤ (b:ℝ)*(5*Blocking.AxisPivot.rate C D ε * x) :=
    mul_le_mul_of_nonneg_left (refresh_le h w) (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast w.count t) (by positivity))
  have k := toll_bound h w.pos r₁
  unfold Spent at s₁
  rw [Nat.cast_add] at k ⊢
  calc
    _ ≤ 2000*x*b+b*(5*Blocking.AxisPivot.rate C D ε*x) := by
      unfold x at *;linarith
    _ = (2000+5*Blocking.AxisPivot.rate C D ε)*x*b := by ring
    _ ≤ (2000+5*Blocking.AxisPivot.rate C D ε)*x*(2*((G+1:ℕ):ℝ)^(1/2:ℝ)) :=
      mul_le_mul_of_nonneg_left l (by positivity)
    _ = _ := by unfold x bound rate;ring

end
end FastLDMI.Arms.Finish
