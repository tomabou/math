import NR53.TieLabOuterCall

/-! A fixed multiplicative delay can always be included in the program constant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}

theorem constant_delay {X Y : Type} {a : I → X} {b : I → Y} {T : I → ℝ}
    {U V : I → ℕ} (p : Paced F a b T U) (w : ℕ) (l : ∀ i, U i ≤ w*V i) :
    Paced F a b T V := by
  obtain ⟨f,C,D,h⟩ := p
  refine ⟨f,C,D*w,fun i n K q z => h i n K q ?_⟩
  exact (Nat.mul_le_mul_left D (l i)).trans (by rwa [← Nat.mul_assoc])

theorem Solver.actual (s : Solver F δ) (a : I → Call F) :
    Paced F (fun i => input (a i).x (a i).u (a i).b)
      (fun i => display (s.out (a i))) (fun i => s.bill (a i))
      (fun i => logFactor (s.H*(a i).N)) := s.program.pull a

end NR53.Branched.Rescan.Outer
