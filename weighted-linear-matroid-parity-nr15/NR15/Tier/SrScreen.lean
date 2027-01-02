import NR53.TieLabSparseCorrect
import NR15.Run.Compile

/-! One direct movement on an augmented panel. The saved stacks retain
only scalar data. Projecting the full panel to off-owner contacts
reproduces the input of the ordinary search. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}

abbrev cols (z : Cabinet F) := z.1.1.1.1.1.1
abbrev rows (z : Cabinet F) := z.1.1.1.1.1.2
abbrev pins (z : Cabinet F) := z.1.1.1.1.2.1
abbrev board (z : Cabinet F) := z.1.1.1.1.2.2.1

def Bounded (z : Cabinet F) : Prop :=
  ∀ i j, (rows z ≤ i ∨ cols z ≤ j) → board z i j = 0

def mask (z : Cabinet F) (f : Grid F) :=
  rectangle (rows z) (cols z) (fun i j =>
    if pins z i = pins z j then 0 else f (i+1) (j+1))

def plug (z : Cabinet F) (f : Grid F) : Cabinet F :=
  let a := z.1.1.1.1
  (((((a.1,a.2.1,mask z f,a.2.2.2),z.1.1.1.2),z.1.1.2),z.1.2),z.2)

theorem bounded_hop (z : Cabinet F) : Bounded (hopBack z) := by
  intro i j h
  change rectangle (rows (hopBack z)) (cols (hopBack z))
    (undoAt (climb z).1.1.1.1 (climb z).2) i j = _
  rcases h with h|h
  · exact congrFun (tab_out _ _ h) _
  unfold rectangle
  by_cases e : i < rows (hopBack z)
  · rw [tab_in _ _ e]
    exact tab_out _ _ h
  exact congrFun (tab_out _ _ (le_of_not_gt e)) _

theorem masked (b : Stacked R z P)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (v : Depicts (rows z) C D.c f) (l : Bounded z) :
    mask (thin z) f = board z := by
  change mask z f = _
  funext i j
  by_cases e : i < rows z
  · by_cases d : j < cols z
    · rw [mask,rectangle_in _ e d]
      exact visible b q v ⟨i,e.trans_le b.root.data.bound⟩ ⟨j,d.trans_eq b.root.data.length⟩ e
    rw [l _ _ (.inr (le_of_not_gt d)),mask,rectangle,tab_in _ _ e,tab_out _ _ (le_of_not_gt d)]
  rw [l _ _ (.inl (le_of_not_gt e)),mask,rectangle,tab_out _ _ (le_of_not_gt e)]

theorem scan_eq (b : Stacked R z P)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (v : Depicts (rows z) C D.c f) (l : Bounded z) :
    travel (armed (plug (thin z) f)) = (contact z,elapsed z) := by
  have h : armed (plug (thin z) f) = armed z := by
    rw [armed,armed,plug]
    dsimp only
    rw [masked b q v l]
    rfl
  rw [h]
  rfl

abbrev Command (F : Type) := MapData F × ℕ

def round (z : Cabinet F) (c : Command F) :=
  backward (forward z (unplug c.1) c.2)

theorem round_eq (z : Cabinet F) :
    round (thin z) (contact z,elapsed z) = thin (hopBack z) :=
  round_exact _

end NR15.Small.Screen
