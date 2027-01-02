import NR15.Arch.Pivot
import NR15.Arch.Veil
import NR15.Contact.Finish
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Arch

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix NR15.Contact
open NR53.Repair NR53.Repair.Actual.Forest
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l d : ℕ}
  {A C V U : Matrix (Fin n) (Fin n) F} {X : List (Fin n)} {Z Y : Set (Fin n)} 
  {e : Fin m ↪ Fin n} {s : Fin n → Bool}

abbrev Parcel (F : Type) := Flip.Board F × Move F

def point (a : Parcel F) (i j : ℕ) :=
  if a.2.2.1 i = 0 then if a.2.2.1 j = 0 then
    Flip.cell a.1 (a.2.2.2 i) (a.2.2.2 j) else 0 else 0

def mirror (a : Parcel F) (i j : ℕ) := point a j i

def deliver (a : Parcel F) := (rectangle a.2.1.2 a.2.1.1 (point a),
  rectangle a.2.1.1 a.2.1.2 (mirror a))

def run (x : Flip.Request F) (R : Grid F × Grid F) (a : Move F) :=
  deliver (Flip.run (swap x R),a)

variable {D : Matrix (Fin m) (Fin m) F} {c : Mem F} {g : Mem ℕ} {j : Fin m}
  {d' : ℕ} {s' : Fin n → Bool} {B : Flip.Board F}

theorem sent (q : Copy C D e c g d' s) (b : Flip.Encodes B A s') :
    Handoff.Twin d' m (trim e c A) (deliver (B,(m,d'),c,g)) := by
  have v (i j : Fin m) :
      point (B,(m,d'),c,g) i.val j.val = trim e c A i j := by
    rw [reading]
    change (if c i.val = 0 then if c j.val = 0 then Flip.cell B (g i.val) (g j.val)
      else 0 else 0) = _
    rw [q.loc,q.loc,b.read]
  constructor
  · intro i j u w
    exact (rectangle_in _ u w).trans (v i j)
  intro i j u w
  exact (rectangle_in _ u w).trans (v j i)

variable {x : Flip.Request F} {R : Grid F × Grid F} {K : Matrix (Fin n) (Fin n) F}

theorem live [NeZero n] [NeZero m]
    (g₀ : Flip.Correct x A s X) (p : Principal X A C) (b : Alt C)
    (v : Graded U s id) (t : A = transport U K) (f : Handoff.Twin d n K R)
    (u : ∀ i : Fin n, s i = true ↔ i.val < d)
    (w : Copy C D e c g d' (switched s X)) (r : IsUnit U)
    (y : Block Z U) (a : ∀ i ∈ Z, i ∉ X)
    (z : ∀ i ∈ Z, ∃ j, e j = i ∧ c j.val = 0) :
    ∃ T, Handoff.Twin d' m T (run x R ((m,d'),c,g)) ∧ transport (U.submatrix e e) T = D := by
  have q := (reduced g₀ p b (clear y a) r v t f u).2
  exact ⟨_,sent w q,image w y r z⟩


end NR15.Arch
