import NR15.Contact.Read

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {n m r w h k g : ℕ}
  {A C : Matrix (Fin n) (Fin n) F} {X : List (Fin n)} {s : Fin n → Bool}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {x : Flip.Request F} {i j : Fin n}
  {I : Type*} {δ : ℝ}

structure Ready (x : Flip.Request F) (π : Aux.Table F)
    (A C : Matrix (Fin n) (Fin n) F) (s : Fin n → Bool) (Z : ℕ → Fin n → F)
    (X : List (Fin n)) : Prop where
  data : Labels A s Z π
  correct : Flip.Correct x A s X
  principal : Principal X A C
  alt : Alt C
  safe : away X (Aux.width π) Z

def run (b : Box F) := Flip.run (amend b)
def lookup (b : Box F) (i j : ℕ) := Flip.cell (run b) i j

namespace Ready

variable (b : Ready x π A C s Z X)
include b

theorem valid : Principal (X.map (Fin.castAdd (Aux.width π)))
    (table A (carrier (Aux.width π) Z)) (table C (carrier (Aux.width π) Z))
    ∧ Regular (corner (table A (carrier (Aux.width π) Z)) (X.map (Fin.castAdd (Aux.width π)))) :=
  (batch b.safe).valid b.principal b.correct.src.alt b.correct.nodup b.correct.legal

theorem correct_input :
    Flip.Correct (amend (x,π)) (table A (carrier (Aux.width π) Z))
      (colorsAt (x,π) n) (X.map (Fin.castAdd (Aux.width π))) :=
  ⟨b.data.encode b.correct,mask b.correct π,b.correct.nodup.map (batch b.safe).inj,b.valid.2⟩

theorem actual : Flip.Encodes (run (x,π)) (table C (carrier (Aux.width π) Z))
    (switched (colorsAt (x,π) n) (X.map (Fin.castAdd (Aux.width π)))) :=
  Flip.correct b.correct_input b.valid.1 (Contact.alt b.alt _)

theorem old_old (i j : Fin n) :
    lookup (x,π) i.val j.val = C i j :=
  (b.actual.read (Fin.castAdd (Aux.width π) i) (Fin.castAdd _ j)).trans (oo i j)

theorem new_old {i : ℕ} (a : i < Aux.width π) (j : Fin n) :
    lookup (x,π) (n+i) j.val = (Z i ᵥ* C) j :=
  (b.actual.read (Fin.natAdd n ⟨i,a⟩) (Fin.castAdd _ j)).trans (xo _ j)

theorem old_new (i : Fin n) {j : ℕ} (a : j < Aux.width π) :
    lookup (x,π) i.val (n+j) = (C *ᵥ Z j) i :=
  (b.actual.read (Fin.castAdd _ i) (Fin.natAdd n ⟨j,a⟩)).trans (ox i _)

theorem new_new {i j : ℕ} (a : i < Aux.width π) (d : j < Aux.width π) :
    lookup (x,π) (n+i) (n+j) = Z i ⬝ᵥ C *ᵥ Z j :=
  (b.actual.read (Fin.natAdd n ⟨i,a⟩) (Fin.natAdd n ⟨j,d⟩)).trans (xx _ _)

theorem after (j : ℕ) (a : j < Aux.width π) (i : Fin n) (v : Z j i ≠ 0) :
    switched s X i = true ↔ j < Aux.height π := by
  have u : i ∉ X := fun h => v (b.safe j a i h)
  rw [switched,ite_eq_right u]
  exact b.data.color j a i v
end Ready


end NR15.Contact
