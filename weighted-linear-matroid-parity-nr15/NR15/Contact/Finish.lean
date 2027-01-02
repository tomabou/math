import NR15.Contact.Reindex

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {n m r w h k g : ℕ}
  {A C : Matrix (Fin n) (Fin n) F} {X : List (Fin n)} {s : Fin n → Bool}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {x : Flip.Request F} {i j : Fin n}
  {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {D : Matrix (Fin m) (Fin m) F} {c : Mem F} {d : Mem ℕ}
open NR53.Skew.Hubs
open scoped Classical

abbrev Move (F : Type) := (ℕ × ℕ) × (Mem F × Mem ℕ)
abbrev Issue (F : Type) := (ℕ × ℕ) × ℕ × Flip.Board F × Move F
abbrev send (b : Box F) (a : Move F) : Issue F := (b.2.1,b.1.1.1,run b,a)

def left (a : Issue F) (i j : ℕ) :=
  if a.2.2.2.2.1 j = 0 then Flip.cell a.2.2.1 (a.2.1+i) (a.2.2.2.2.2 j) else 0
def right (a : Issue F) (i j : ℕ) :=
  if a.2.2.2.2.1 i = 0 then Flip.cell a.2.2.1 (a.2.2.2.2.2 i) (a.2.1+j) else 0
def square (a : Issue F) (i j : ℕ) :=
  Flip.cell a.2.2.1 (a.2.1+i) (a.2.1+j)

def finish (a : Issue F) : Aux.Table F :=
  (a.1,rectangle a.1.2 a.2.2.2.1.1 (left a),rectangle a.2.2.2.1.2 a.1.1 (right a),
    rectangle a.1.2 a.1.1 (square a))

def move (b : Box F) (a : Move F) := finish (send b a)

theorem Ready.move (b : Ready x π A C s Z X)
    (p : Copy C D e c d r (switched s X))
    (q : ∀ i < Aux.width π, Survive e c (Z i)) :
    Aux.Updated D r (restrict F e) Z π (Contact.move (x,π) ((m,r),c,d)) := by
  refine ⟨rfl,b.data.size,?_,?_,?_,?_⟩
  · intro i a j v
    exact (p.color j).symm.trans (b.after _ a _ v)
  · intro i hi j
    change i < Aux.height π at hi
    have u := hi.trans_le b.data.size
    change rectangle (Aux.height π) m _ i j.val = (restrict F e (Z i) ᵥ* D) j
    rw [rectangle_in _ hi j.isLt,(q i u).left p]
    change (if c j.val = 0 then lookup (x,π) (x.1.1+i) (d j.val) else 0) = _
    rw [b.correct.src.size,p.loc,b.new_old u]
  · intro i hi j hj
    change j < Aux.width π at hj
    change rectangle r (Aux.width π) _ i.val j = (D *ᵥ restrict F e (Z j)) i
    rw [rectangle_in _ hi hj,(q j hj).right p]
    change (if c i.val = 0 then lookup (x,π) (d i.val) (x.1.1+j) else 0) = _
    rw [b.correct.src.size,p.loc,b.old_new _ hj]
  intro i hi j hj
  change i < Aux.height π at hi;change j < Aux.width π at hj
  have u := hi.trans_le b.data.size
  change rectangle (Aux.height π) (Aux.width π) _ i j =
    restrict F e (Z i) ⬝ᵥ D *ᵥ restrict F e (Z j)
  rw [rectangle_in _ hi hj,(q i u).pair (q j hj) p]
  change lookup (x,π) (x.1.1+i) (x.1.1+j) = _
  rw [b.correct.src.size,b.new_new u hj]


end NR15.Contact
