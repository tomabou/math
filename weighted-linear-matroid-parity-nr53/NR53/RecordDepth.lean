import NR53.BranchSave
import NR53.TrueDepth

/-! Exactly those branches shortened to zero must now pop.
The heights and lengths of the buried frames remain consistent. -/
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
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
namespace Recording
variable (g : Guide E) 
  (x₀ : Data F)

def dueNow (h : Fin n → Pile F) (t : ℕ) (i : Fin n) :=
  g.stage.level i = 1 ∧ endsAt (h i) t

theorem at_zero (r : dueNow g h t i) :
    (Save.record g x₀ h t i).1 = 0 ∧ (Save.record g x₀ h t i).2 = (h i).2 := by
  have f : ¬Save.Fused g (g.toHead i) := by
    intro b
    have a : g.stage.level (g.stage.pin i) = 2 := b.1
    rw [g.stage.common,r.1] at a
    omega
  simp [Save.record,f,Save.update,r.1,r.2.2,Pile.resize]

theorem settled (b : TrueDepth (h i)) (r : ¬dueNow g h t i)
    (l : g.stage.level i = 1 → 0 < (h i).1 → t ≤ (h i).1)
    (v : 0 < t) : TrueDepth (Save.record g x₀ h t i) := by
  unfold Save.record
  split
  · apply b.resize
    rw [longer]
    split <;> omega
  rw [Save.update]
  split
  · exact b.add v _ _ _ _
  split
  next y =>
    apply b.resize
    by_cases m : (h i).1 = 0
    · simp [m]
    have e := l y (Nat.pos_of_ne_zero m)
    have d : (h i).1 ≠ t := fun q => r ⟨y,Nat.pos_of_ne_zero m,q⟩
    omega
  exact b

end Recording
end NR53.Phys
