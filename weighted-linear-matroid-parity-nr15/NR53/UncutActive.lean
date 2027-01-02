import NR53.UncutInherit
import NR53.MassDebit

/-! The active classes stay active through later stops. The bit is used only in the proof of the amortized bound. -/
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
open Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}
open Held.Online.Flex.Mass
open Stages Packing

def bright (w : Look R z P) (j : ℕ) : Bool :=
  decide (∃ i : Fin n, i.val+1 = j ∧ w.guide.stage.level i = 2)

theorem bright_iff (w : Look R z P) (i : Fin n) :
    bright w (i.val+1) = true ↔ w.guide.stage.level i = 2 := by
  simp [bright,Fin.val_inj]

theorem uniform_side (w : Look R z P) (y : Labels w.guide.stage.pin p₀)
    (i : ℕ) (v : i < n+1) : bright w (p₀ i) = bright w i := by
  cases i with
  | zero => rw [y.zero]
  | succ i =>
    let j : Fin n := ⟨i,Nat.lt_of_succ_lt_succ v⟩
    rw [y.axis j,Bool.eq_iff_iff,bright_iff,bright_iff w j,w.guide.stage.common]

theorem bright_more (w : Look R z P) (y : Look w.peel.hubs (hopBack z) w.peel.parts) :
    Later (n+1) (bright w) (bright y) := by
  intro i _ h
  obtain ⟨j,t,g⟩ := of_decide_eq_true h
  subst i
  exact (bright_iff y _).mpr (w.grows y _ g)

theorem side_before (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F) :
    Held.Online.Flex.Mass.Side (n+1) (owners z) (labels (control z v b₁)) (bright w) true := by
  have l := marks_stage w h v
  have e := owner_labels w.state.root.data
  refine ⟨uniform_side w l,?_⟩
  rintro (_|i) x f
  · rw [e.zero,l.zero]
  let j : Fin n := ⟨i,Nat.lt_of_succ_lt_succ x⟩
  rw [e.axis j,l.axis j,already w j (mt (bright_iff w j).mpr f)]

theorem side_after (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F) :
    Held.Online.Flex.Mass.Side (n+1) (owners (hopBack z)) (labels (control z v b₁)) (bright w) false := by
  have l := marks_stage w h v
  have e := owner_labels w.next.root.data
  refine ⟨uniform_side w l,?_⟩
  rintro (_|i) x f
  · rw [e.zero,l.zero]
  let j : Fin n := ⟨i,Nat.lt_of_succ_lt_succ x⟩
  have a : bright w (j.val+1) = true := Bool.eq_true_of_not_eq_false f
  rw [e.axis j,l.axis j,not_popped w j ((bright_iff w j).mp a)]

end Uncut

end NR53.Phys
