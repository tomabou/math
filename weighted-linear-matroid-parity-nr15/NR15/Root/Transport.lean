import NR15.Root.Footprint

/-! Evaluate a compact candidate family directly in the root form. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR53.Skew NR53.Wedge Finset Matrix Binary
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {i : J} {k : I} {X : Finset J} {Z : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}

open Tags

def column (I : Type) (a : ∀ i, Y i) (i : J) : Bool → Plain I Y
  | false => .inl (.inr i)
  | true => .inr ⟨i,a i⟩

def single (Y : J → Type) (k : I) : Plain I Y := .inl (.inl k)

def portion (o a : ∀ i, Y i) (Z : Finset I) :=
  Binary.packet (column I a) (single Y) (changes o a) Z

theorem image : used o a Z = (portion o a Z).image Sum.inl := by
  unfold used next portion Binary.packet
  rw [Finset.image_image]
  congr 1
  funext x
  rcases x with ⟨i,_|_⟩|k
  · simp [axisOf,stepPair,column,hub,pivot]
  · rfl
  rfl

theorem injective :
    Function.Injective (axisOf (column I a) (single Y) X Z) := by
  intro x y e
  have h : axisOf (stepPair I a a a) (unit Y) X Z =
      Sum.inl ∘ axisOf (column I a) (single Y) X Z := by
    funext z
    rcases z with ⟨i,_|_⟩|k
    · simp [axisOf,stepPair,column,hub,pivot]
    · rfl
    rfl
  exact step_injective (o:=a) (a:=a) (b:=a) (I:=I) (X:=X) (Z:=Z) (by rw [h]; exact congrArg Sum.inl e)

def vectors (hub : J → I → F) (arms : ∀ i, Y i → I → F) : Plain I Y → I → F :=
  Sum.elim (Sum.elim (axis F) hub) (fun i => arms i.1 i.2)

theorem evaluate {v : J → Channel F I} {A : Form F (I → F)}
    {H : J → I → F} {u : ∀ i, Y i → I → F}
    (off : ∀ j, o j = a j → v j = 1)
    (on : ∀ j, o j ≠ a j → v j = gen F (H j) * gen F (u j (a j))) :
    contract (testAxes A Z) v ≠ 0 ↔
      Schur.Nonsingular (augmented (A.table (vectors H u))) (used o a Z) := by
  rw [image,restrict]
  exact Gram.regular injective (fun _ _ => rfl)
    (fun j e => off _ (by simpa using e)) (fun j e => on _ (mem_changes.mp e))

end NR15.Root.Board
