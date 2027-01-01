import FastLDMI.Blocking.Pipe.Tree.NeedleLift

/-! A compact kernel calculation supplies the exact direction for restoring a selected component. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

namespace Needle
variable {f : Fin k → Fin N} {Y Z : Sq K k} {a₀ b₀ : Fin k → K} {p₀ : Fin N → K}

open MM.Schur (selector core mul_selector)
variable {w : Flags N}

theorem small_alt (h : Alt A) (f : Fin k → Fin N) : Alt (core A f) :=
  ⟨fun i => h.diag _,fun i j => h.skew _ _⟩

def test (A : Sq K N) (f : Fin k → Fin N) (b : Fin N → K) :=
  constrained (core A f) (b ∘ f)

theorem test_iff (e : MM.Schur.Chosen w f) (d : Alt A) :
    test A f p₀ *ᵥ a₀ = 0 ↔ flat A (mask w) p₀ (selector K f *ᵥ a₀) := by
  rw [test,constrained_kernel (small_alt d f),Arms.flat,lift_dot]
  apply and_congr_left
  intro _
  constructor
  · intro z
    refine ⟨lift_supp e _,?_⟩
    intro i m
    obtain ⟨j,rfl⟩ := (e.range _).mp m
    exact (lift_map _ _ _ _).trans (congrFun z j)
  intro z
  exact funext fun i => (lift_map _ _ _ _).symm.trans (z.2 _ (selected_mem e i))

theorem test_kernel (e : MM.Schur.Chosen w f) (d : Broken A (mask w)) (p : Fin N → K) :
    ∃ a, test A f p *ᵥ a = 0 ∧ a ≠ 0 := by
  obtain ⟨b,y,z⟩ := d.pole p
  refine ⟨b ∘ f, (test_iff e d.alt).mpr ?_,?_⟩
  · rw [lift_exact e y.1.1];exact y
  intro h
  apply z
  rw [←lift_exact e y.1.1,h,Matrix.mulVec_zero]

theorem nonzero (e : MM.Schur.Chosen w f) (h : a₀ ≠ 0) :
    selector K f *ᵥ a₀ ≠ 0 :=
  fun z => h (funext fun i => (lift_local e a₀ i).symm.trans (congrFun z (f i)))

end Needle

end
end FastLDMI.Blocking.Tree
