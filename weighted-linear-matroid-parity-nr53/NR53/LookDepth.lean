import NR53.PopPrice
import NR53.RecordDepth
import NR53.StackPop

/-! Every completed clock step again has consistent stacks. -/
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
namespace StepView
variable (w : Look R z P)
include w

theorem bounds (i) (e : w.guide.stage.level i = 1) (q : 0 < (piles n z i).1) :
    elapsed z ≤ (piles n z i).1 := by
  have f := mt (w.guide.hot i).mpr (by omega)
  have b : w.guide.stage.pin i = R.hub (R.ofAxis i) := ite_eq_right f
  have u : (piles n z i).1 = (piles n z (w.guide.stage.pin i)).1 := by
    rw [b]
    exact (w.state.saved (R.ofAxis i)).size i rfl
  rw [u] at q ⊢
  exact w.safe_at (w.guide.toHead i) ((w.guide.stage.common i).trans e) q

theorem marked (i : Fin n) :
    w.opening (w.parts.ofAxis i) ↔ Recording.dueNow w.guide (piles n z) (elapsed z) i := by
  change w.guide.stage.level (w.guide.stage.pin i) = 1 ∧
      endsAt (piles n z (w.guide.stage.pin i)) (elapsed z) ↔ _
  rw [w.guide.stage.common,Recording.dueNow]
  refine and_congr_right fun v => ?_
  have y := mt (w.guide.hot i).mpr (by omega)
  have e : w.guide.stage.pin i = R.hub (R.ofAxis i) := ite_eq_right y
  rw [e,endsAt,endsAt,(w.state.saved _).size i rfl]

theorem released (i) (e : w.opening (w.parts.ofAxis i)) :
    (w.stored i).1 = 0 ∧ (w.stored i).2 = (piles n z i).2 :=
  Recording.at_zero w.guide _ ((marked w i).mp e)

theorem newpile : piles n (hopBack z) = w.peel.pile :=
  funext fun i => w.registered.pop i

theorem next_depth (v : ∀ i, TrueDepth (piles n z i)) (i) : TrueDepth (piles n (hopBack z) i) := by
  rw [newpile w]
  refine Released.valid w.peel ?_ ?_ i
  · intro j q
    unfold TrueBelow
    rw [(released w _ q).2]
    exact (v _).below
  intro j q
  exact Recording.settled w.guide _ (v j) (mt (marked w j).mpr q) (bounds w _) w.pos

end StepView
end NR53.Phys
