import Rank2.HeightLang.Integral

/-! Every term has some fractional representation. This elementary
bound establishes existence only. A separate checker searches for a
representation within the budget actually requested. -/
set_option autoImplicit false
namespace Rank2.Synth
variable {K : Type} [Field K] {x : ℕ → K} {b c : ℕ} {y z : K}

theorem Integral.fraction (hy : Integral x b y) : Fraction x b y :=
  ⟨1,one_ne_zero,(Integral.one x).mono (Nat.zero_le _),by rwa [mul_one]⟩

namespace Fraction

theorem mono (hy : Fraction x b y) (h : b ≤ c) : Fraction x c y := by
  obtain ⟨a,ha,h₁,h₂⟩ := hy
  exact ⟨a,ha,h₁.mono h,h₂.mono h⟩

theorem neg (hy : Fraction x b y) : Fraction x b (-y) := by
  obtain ⟨a,ha,h₁,h₂⟩ := hy
  exact ⟨a,ha,h₁,by rw [neg_mul];exact h₂.neg⟩

theorem inv (hy : Fraction x b y) : Fraction x b y⁻¹ := by
  by_cases he : y = 0
  · rw [he,inv_zero]
    exact ((Integral.zero x).mono (Nat.zero_le _)).fraction
  obtain ⟨a,ha,h₁,h₂⟩ := hy
  exact ⟨y*a,mul_ne_zero he ha,h₂,by rwa [inv_mul_cancel_left₀ he]⟩

theorem mul (hy : Fraction x b y) (hz : Fraction x c z) : Fraction x (b+c) (y*z) := by
  obtain ⟨a,ha,h₁,h₂⟩ := hy
  obtain ⟨d,hd,h₃,h₄⟩ := hz
  exact ⟨a*d,mul_ne_zero ha hd,h₁.mul h₃,by rw [mul_mul_mul_comm];exact h₂.mul h₄⟩

theorem add (hy : Fraction x b y) (hz : Fraction x c z) : Fraction x (b+c+1) (y+z) := by
  obtain ⟨a,ha,h₁,h₂⟩ := hy
  obtain ⟨d,hd,h₃,h₄⟩ := hz
  refine ⟨a*d,mul_ne_zero ha hd,(h₁.mul h₃).mono (Nat.le_succ _),?_⟩
  rw [add_mul,← mul_assoc y,mul_left_comm z a]
  exact (h₂.mul h₃).add (h₁.mul h₄)

end Fraction

theorem represent (t : Tm) (x : ℕ → K) : ∃ b, Fraction x b (t.eval x) := by
  induction t with
  | var i => exact ⟨1,(Integral.var x i).fraction⟩
  | zero => exact ⟨0,(Integral.zero x).fraction⟩
  | one => exact ⟨0,(Integral.one x).fraction⟩
  | neg t ht => obtain ⟨b,h⟩ := ht; exact ⟨b,h.neg⟩
  | inv t ht => obtain ⟨b,h⟩ := ht; exact ⟨b,h.inv⟩
  | add s t hs ht =>
    obtain ⟨b,h⟩ := hs
    obtain ⟨c,g⟩ := ht
    exact ⟨b+c+1,h.add g⟩
  | mul s t hs ht =>
    obtain ⟨b,h⟩ := hs
    obtain ⟨c,g⟩ := ht
    exact ⟨b+c,h.mul g⟩

end Rank2.Synth
