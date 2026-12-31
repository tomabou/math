import NR53.UncutScreen
import NR53.ViewRun

/-! A normalized card has age zero or one. In both cases its source values and the stored hub suffice to determine the physical coefficient, even when the entire matrix field is blank. -/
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

def unplug (u : MapData F) : MapData F :=
  ((u.1.1,u.1.2.1,(fun _ _ => 0),u.1.2.2.2),u.2)

theorem short_age (u : MapData F) (i : ℕ) :
    (lookup (reselect u).1 (reselect u).2 i).1.2.1 ≤ 1 := by
  simp only [lookup,reselect,tab]
  split
  · simp only [pinCard];split <;> decide
  · exact Nat.zero_le _

theorem unplug_factor (u : MapData F) (i : ℕ)
    (l : (lookup u.1 u.2 i).1.2.1 ≤ 1) :
    factorAt (unplug u) i = factorAt u i := by
  have d (k : ℕ) : Front.read (unplug u).1 (lookup (unplug u).1 (unplug u).2 i) k =
      Front.read u.1 (lookup u.1 u.2 i) k := by
    change Front.read _ (lookup u.1 u.2 i) _ = _
    unfold Front.read
    rcases (show (lookup u.1 u.2 i).1.2.1 = 0 ∨ (lookup u.1 u.2 i).1.2.1 = 1 by omega) with a|a <;> simp [a,unplug]
  rw [factorAt,factorAt,d,d]
  rfl

abbrev Control (F : Type) := Dock F × Pocket F
def control (z : Cabinet F) (v : Held.Frame F) (s : Pocket F) : Control F :=
  (dock z.1.1 v,s)

def reduced (a : Control F) : Reserve.Config F :=
  (recover a.1 (fun _ _ => 0) 0 a.2).1

theorem reduced_eq (h : Denotes z n b₁) (v : Held.Frame F) :
    reduced (control z v b₁) =
      (unplug (contact z),z.1.1.1.1.1.2,n,0) := by
  let f := fun t : Reserve.Config F => (unplug t.1,t.2.1,t.2.2.1,(0:ℕ))
  exact congrArg f (h v)

theorem reduced_factor (h : Denotes z n b₁) (v : Held.Frame F) (i : ℕ) :
    factorAt (reduced (control z v b₁)).1 i = factorAt (contact z) i := by
  rw [reduced_eq h]
  exact unplug_factor _ _ (short_age _ _)

theorem fixed_reduced : Fixed F (reduced (F:=F)) :=
  (fixed_recover Fixed.left (Fixed.lit 0).empty.empty (.num 0) Fixed.right).fst

end Uncut

end NR53.Phys
