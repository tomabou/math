import NR53.RealTrace
import NR53.StackWalk

/-! All stored branches in an actual traversal continue
to describe the same original principal supports. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}

variable [DecidableEq F] {z : Cabinet F}
open Reprice
variable {K : Type} {τ : Task K n} {S : Finset K}
namespace History

theorem hop (m : History τ A s z S) (w : Look R z P) :
    History τ A s (hopBack z) S := by
  obtain ⟨u,l⟩ := m.physical
  rw [(printed w.state.root.data).1,(printed w.state.root.data).2] at l
  refine ⟨?_,StepView.next_depth w m.depth,m.paint,?_⟩
  · rw [(printed w.next.root.data).1,(printed w.next.root.data).2]
    exact StepView.fresh w l
  intro k y
  rw [StepView.quote w,StepView.quote w,← m.fee k y]
  have e := Recording.pair_sum (t := elapsed z) w.guide l w.state.saved m.depth k
  exact (add_add_add_comm ..).trans (by rw [e,add_zero])

theorem advance {z' : Cabinet F} (m : History τ A s z S) (q : Walk R z P z') :
    History τ A s z' S := by
  induction q with
  | stop => exact m
  | step w _ ih => exact ih (m.hop w)

end History
end NR53.Phys
