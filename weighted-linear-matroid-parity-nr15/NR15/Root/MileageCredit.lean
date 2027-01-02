import NR15.Root.MileageBuild

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mileage
open NR53 Real Finset NR15.Root.Vault
open NR15.Root.Board.Phase
variable {R N G m q W a b t k i j w y d u r : ℕ} {ε : ℝ}

variable {s : Scale N R G ε} {f : Bool} {l H U c m' q' W' : ℕ}

variable {o H' : ℕ}
variable (p : Sizes N R G o m q u b t) (a₀ : Charge R G W m q u d H)
    (e : Scale N R G ε)
variable (g : Post R G q m u H d q' H')
include g

theorem paid_hold (h : replace R G (temp R G q m u) ≠ true) :
    use R G (credit R G q' H') ≤
      use R G (credit R G q H) + use R G (count R G m d) := by
  rw [← use_add]
  apply use_mono
  rw [g.width,ite_eq_right h,credit,credit,count,count,count,temp]
  split
  · simp
  split
  · exact g.lower
  exact le_rfl

include a₀ in
theorem paid_reset (n : R ≤ G^8) (h : replace R G (temp R G q m u) = true) :
    (G:ℝ)*8*((R:ℝ)+√(R:ℝ)*temp R G q m u) +
        64*use R G (credit R G q' H') ≤
      64*(use R G (credit R G q H) + use R G (count R G m d)) := by
  let x := temp R G q m u
  have v : R < x^2 := by simpa [x,replace,early,n.not_gt] using h
  have b : changeBase R G x = true := by simp [changeBase,early,n.not_gt,v]
  have t : √(R:ℝ) ≤ x := sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast v.le⟩
  have z : (R:ℝ) ≤ √(R:ℝ)*x := by
    simpa [mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) R)] using
      mul_le_mul_of_nonneg_left t (sqrt_nonneg (R:ℝ))

  have u₀ : (x:ℝ) ≤ 4*(credit R G q H + (count R G m d:ℝ)) := by
    simp only [credit,count,ite_eq_right n.not_gt]
    split
    next e =>
      have y := (a₀.mid n e).2.2
      have x₀ : x = u := ite_eq_left e
      rw [x₀] at t ⊢
      linarith
    next e =>
      have x₀ : x = q+m := ite_eq_right e
      rw [x₀,Nat.cast_add]
      linarith [Nat.cast_nonneg (α:=ℝ) q,Nat.cast_nonneg (α:=ℝ) m]
  have r : credit R G q' H' = 0 := by
    rw [g.reset b,g.width,ite_eq_left h]
    simp [credit,count]
  rw [r,use_zero]
  have t₀ := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) G)
  have t₁ := mul_le_mul_of_nonneg_left u₀ (show 0 ≤ √(R:ℝ)*G by positivity)
  unfold use
  unfold x at t₀ t₁
  linarith only [t₀,t₁]

end NR15.Root.Mileage
