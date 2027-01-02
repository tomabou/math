import NR53.PadMany

/-! The adaptive scheduler sees exactly the same coordinate values with additional internal workspace. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Replace
open Matrix Finset Elim
variable {F : Type} [Field F] {X : Type} {I : Type*} {n t i b d : ℕ}
namespace Adaptive
variable [DecidableEq F] {s : ℝ}

section

omit [DecidableEq F] in
theorem same_width {S : Type} {m : ℕ} {f : RuleAt F S} {V : Grid F}
    (u : S) (h : t ≤ m) (e : ∀ w j z, Pad t (f w j z).1.2) (p : ∀ i, Pad t (V i)) :
    run f m d 0 u V = run f t d 0 u V := by
  have q (n : ℕ) (g : t ≤ n) :
      run f n d 0 u V =
        (Replace.run false (frozen f V u) n d 0 V,before f V u (0+2^d)) :=
    match_run (followed f V u) (fun _ _ => (e _ _ _).grow g)
      ⟨fun i _ => (p i).grow g,fun _ _ => by simp [seq,adjust]⟩
  rw [q m h,q t le_rfl,initial_run (f:=frozen f V u) h (fun _ _ => e _ _ _) p]

end

end Adaptive

end NR53.Replace
