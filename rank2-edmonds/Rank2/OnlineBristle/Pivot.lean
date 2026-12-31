import Rank2.OnlineThin.Parse
import Rank2.Forest.Bristle

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Elim Code Run Forest.Space Forest.Bristle OnlineThin Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Address I] [Field K] [DecidableEq K] {g : Gauge K} {x : A K}
    {h p G : ℕ} {D ε : ℝ} {P : ℕ[X]} {C : UniformMM.Config} {M : Matrix I (Line m) K}
    {y : Bank A I (Line m)}

def Ready (C : UniformMM.Config) (G : ℕ) (D ε : ℝ) :=
  ∀ n : ℕ, 0 < n → ∀ (I J : Type) [Fintype I] [Fintype J] [Address I] [Address J]
    [DecidableEq J], Fintype.card I ≤ n → ∃ w,
      Gauss (solver C n I J) w (8*n) (G*(8*n)) ∧
        (w:ℝ) ≤ D*((Fintype.card J:ℝ)+n)*(n:ℝ)^(5/4+ε)

theorem ready (hε : 0 < ε) :
    ∃ (C : UniformMM.Config) (G : ℕ) (D : ℝ), 0 < D ∧ Ready C G D ε := OnlineThin.speed hε

theorem extra (hε : 0 < ε) (hn : 0 < n)
    (hw : (w:ℝ) ≤ D*((2*m:ℝ)+n)*(n:ℝ)^(5/4+ε)) :
    ((w+inspectMore n (2*m) + 10*m*n : ℕ):ℝ) ≤ (D+80)*((2*m:ℝ)+n)*(n:ℝ)^(5/4+ε) := by
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n:ℝ) ≤ (n:ℝ)^(5/4+ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le ht (by linarith : (1:ℝ) ≤ 5/4+ε)
  have hx := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (2*m:ℝ)+n by positivity)
  unfold inspectMore
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) m)]

theorem pivot_work (hd : 0 < D) (hε : 0 < ε) (hn : 0 < n) (ht : n ≤ 2*k)
    (hw : (w:ℝ) ≤ D*((2*m:ℝ)+n)*(n:ℝ)^(5/4+ε)) :
    matCost n (2*m) 4 + (w + inspectMore n (2*m)) + 10*m*n ≤ n * capacity (D+80) ε m k := by
  have hh := Bristle.charged (by positivity : 0 < D+80) hε hn ht (extra hε hn hw)
  unfold Thin.inspectW at hh
  omega

noncomputable def select (C : UniformMM.Config) (n : ℕ) (y : Bank A I (Line m)) :
    Select A (Thin.Choice (Line m)) :=
  if 0 < n then identify (solver C n I (Line m)) (matrix y) else .label (blank _)

def Height (G : ℕ) (P : ℕ[X]) := ∀ m k n h : ℕ, n ≤ 2*k →
    Thin.inspectH (8*n) (G*(8*n)) h ≤ P.eval (m+k+h)

theorem select_ok (hd : 0 < D) (hε : 0 < ε) (hs : Ready C G D ε)
    (hp : Height G P) (ht : Fintype.card I ≤ 2*k) (hy : Delivers g y x M 4 h) :
    Selects g (select C (Fintype.card I) y) x
      (fun r => r.1 ≤ Fintype.card I ∧ Hits M r.2)
      (Fintype.card I * capacity (D+80) ε m k - 10*m*Fintype.card I) (P.eval (m+k+h)) := by
  unfold select
  split
  · next hn =>
    obtain ⟨w,hw,h₁⟩ := hs _ hn I (Line m) le_rfl
    have ha : Expr g (matrix y) x M (matCost (Fintype.card I) (Fintype.card (Line m)) 4) h :=
      ⟨hy.pack,hy.small⟩
    refine (identified hw ha).weaken ?_ (hp m k _ _ ht)
    rw [show Fintype.card (Line m) = 2*m by simp [Line,mul_comm]] at h₁ ⊢
    push_cast at h₁
    exact Nat.le_sub_of_add_le (pivot_work hd hε hn ht h₁)
  next hn =>
    have hi := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hn)
    exact Selects.label ⟨Nat.zero_le _,0,Matrix.ext fun i => isEmptyElim i⟩

end Rank2.OnlineBristle

