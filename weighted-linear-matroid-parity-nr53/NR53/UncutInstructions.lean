import NR53.UncutPlan
import NR53.UncutRotate

/-! The two scalar instructions use the same center. Closing uses the negative normalized coefficient. Opening restores only the suspended top coefficient at exactly its expiration time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}

def backInput (z : Cabinet F) (v : Held.Frame F) (s : Pocket F) (r : Tops F) : Back F :=
  (control z v s,r,elapsed z)

theorem reduced_head (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F) (i : Fin n) :
    stageKey (reduced (control z v b₁)) i.val = (w.guide.stage.pin i).val := by
  rw [reduced_eq h]
  exact w.lane_head i 0

theorem reduced_drop (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    {r : Tops F} (i : Fin n) (m : r i.val = topValues z i.val) :
    dropAt (backInput z v b₁ r) i.val = w.peel.coeff i := by
  simp only [dropAt,backInput,reduced_eq h,releasedCoeff,m]
  exact w.lane_coeff i 0

theorem enter_correct (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F) :
    Directions z.1.1.1.1.1.2 w.guide.stage.pin (closing w) (entering (control z v b₁)) := by
  refine ⟨rfl,?_,fun i => by rw [closing,w.guide.center,sub_zero],closing_inside w⟩
  intro i
  simp only [entering,moves,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,enterAt,
    reduced_head w h,reduced_factor h,w.view.value]
  rfl

theorem leave_correct (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    {r : Tops F} (m : ∀ i : Fin n, r i.val = topValues z i.val) :
    Directions z.1.1.1.1.1.2 w.guide.stage.pin w.peel.coeff
      (leaving (backInput z v b₁ r)) := by
  refine ⟨rfl,?_,w.peel.shear.pinned,peeling_inside w⟩
  intro i
  simp only [leaving,moves,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,reduced_drop w h v i (m i)]
  rw [show (backInput z v b₁ r).1 = control z v b₁ by rfl,reduced_head w h]

end Uncut

end NR53.Phys
